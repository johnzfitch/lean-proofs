/-
"Eiconal Algebras in Dimension Twenty-Six", equation (23): on the Albert branch
`26 ⊗ 26 = 1 ⊕ 26 ⊕ 52 ⊕ 273 ⊕ 324`, `Sym²V = 1 ⊕ 26 ⊕ 324` and `Λ²V = 52 ⊕ 273`, with irreducible
summands. The summands are defined in `TensorSquare.lean`, and their irreducibility is proved in
`TensorIrreducible.lean` and `Adjoint.lean`.
-/
import AlbertModules.Adjoint
import EiconalAlgebra.Dichotomy

namespace AlbertModules

open EiconalAlgebra EiconalAlgebra.MetricAlgebra EiconalAlgebra.TwoTensor
open Module (Basis finrank End)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)

/-- The five summands of `V ⊗ V` in (23), in the order `1, 26, 52, 273, 324`. -/
noncomputable def parts : Fin 5 → LieSubmodule k E.kerDefect (V ⊗[k] V) :=
  ![line1 hB, part26 hB, part52 hB, part273 hB, part324 hB]

/-- The dimensions of the five summands. -/
def partDim : Fin 5 → ℕ := ![1, 26, 52, 273, 324]

section Rho

variable (h0 : E.rho hB = 0) (hn : finrank k V = 26)

include h0 hn in
lemma finrank_parts (i : Fin 5) : finrank k (parts hB i) = partDim i := by
  fin_cases i
  · exact finrank_line1 hB hn
  · exact finrank_part26 hB h0 hn
  · exact finrank_part52 hB h0 hn
  · exact finrank_part273 hB h0 hn
  · exact finrank_part324 hB h0 hn

include h0 hn in
lemma iSup_parts : ⨆ i, parts hB i = ⊤ := by
  have h1 := (isCompl_altSq_symSq (L := E.kerDefect)).sup_eq_top
  rw [← sup_alt hB h0 hn, ← sup_sym hB h0 hn] at h1
  rw [eq_top_iff, ← h1]
  have h2 := fun i => le_iSup (parts hB) i
  exact sup_le (sup_le (h2 2) (h2 3)) (sup_le (sup_le (h2 0) (h2 1)) (h2 4))

include h0 hn in
lemma iSupIndep_parts : iSupIndep (parts hB) := by
  rw [← LieSubmodule.iSupIndep_toSubmodule]
  refine iSupIndep_of_finrank ?_
  have h1 : ⨆ i, (parts hB i).toSubmodule = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_parts hB h0 hn, LieSubmodule.top_toSubmodule]
  rw [h1, finrank_top, Module.finrank_tensorProduct, hn]
  refine le_of_eq (Eq.trans (Finset.sum_congr rfl fun i _ => finrank_parts hB h0 hn i) ?_)
  decide

include h0 hn in
omit [CharZero k] h0 in
lemma isIrreducible_line1 : LieModule.IsIrreducible k E.kerDefect (line1 hB) := by
  have h1 := finrank_line1 hB hn
  refine irreducible_of (fun h2 => ?_) fun U hU hne => ?_
  · rw [h2] at h1
    exact absurd (h1.symm.trans (finrank_bot k _)) (by norm_num)
  · obtain ⟨t, ht, ht0⟩ := exists_ne_zero_of_ne_bot hne
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hU ht)
    have ha : a ≠ 0 := fun h2 => ht0 (by rw [h2, zero_smul])
    intro s hs
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
    have h3 := U.smul_mem (c * a⁻¹) ht
    rwa [smul_smul, mul_assoc, inv_mul_cancel₀ ha, _root_.mul_one] at h3

include h0 hn in
/-- The five summands in (23) are irreducible modules over `ker D_c`. -/
theorem isIrreducible_parts (i : Fin 5) : LieModule.IsIrreducible k E.kerDefect (parts hB i) := by
  fin_cases i
  · exact isIrreducible_line1 hB hn
  · exact isIrreducible_part26 hB h0 hn
  · exact isIrreducible_part52 hB h0 hn
  · exact isIrreducible_part273 hB h0 hn
  · exact isIrreducible_part324 hB h0 hn

end Rho

/-- `V` is an irreducible module over `ker D_c` on the Albert branch. -/
theorem isIrreducible_V (hn : finrank k V = 26) (h0 : E.rho hB = 0) :
    LieModule.IsIrreducible k E.kerDefect V := by
  have := Module.nontrivial_of_finrank_pos (R := k) (M := V) (by omega)
  refine LieModule.IsIrreducible.mk fun U hU => ?_
  rcases eq_bot_or_eq_top_V hB h0 hn U.toSubmodule (fun x y u hu =>
    U.lie_mem (x := ⟨_, delta_mem_kerDefect hB x y⟩) hu) with h1 | h1
  · exact absurd ((LieSubmodule.toSubmodule_eq_bot _).1 h1) hU
  · exact (LieSubmodule.toSubmodule_eq_top _).1 h1

/-- The module `V` is isomorphic to the summand 26. -/
noncomputable def equivPart26 (hn : finrank k V = 26) (h0 : E.rho hB = 0) :
    V ≃ₗ⁅k, E.kerDefect⁆ part26 hB :=
  { LinearEquiv.ofInjective (opTensor hB ∘ₗ E.mul)
      ((opTensor_injective hB).comp (L_injective hB h0 hn)) with
    map_lie' := fun {X x} => Subtype.ext <| by
      change opTensor hB (E.mul ((X : End k V) x)) = ⁅X, opTensor hB (E.mul x)⁆
      rw [lie_eq_act, act_opTensor hB X.2.1]
      refine congrArg _ (LinearMap.ext fun z => ?_)
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, mul_of_mem hB X.2,
        add_sub_cancel_right] }

/-- The adjoint module `ker D_c` is isomorphic to the summand 52. -/
noncomputable def equivPart52 : E.kerDefect ≃ₗ⁅k, E.kerDefect⁆ part52 hB :=
  { Submodule.equivMapOfInjective (opTensor hB) (opTensor_injective hB)
      E.kerDefect.toSubmodule with
    map_lie' := fun {X Y} => Subtype.ext <| by
      change opTensor hB ((X : End k V) * Y - Y * X) = ⁅X, opTensor hB (Y : End k V)⁆
      rw [lie_eq_act, act_opTensor hB X.2.1] }

omit [CharZero k] in
/-- The Lie algebra acts by zero on the summand 1. -/
lemma lie_line1 (X : E.kerDefect) (t : V ⊗[k] V) (ht : t ∈ line1 hB) : ⁅X, t⁆ = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
  rw [lie_eq_act, map_smul, act_opTensor hB X.2.1, _root_.mul_one, one_mul, sub_self, map_zero,
    smul_zero]

/-- Equation (23). Let `E` be a nondegenerate eiconal algebra of dimension 26 whose algebra `J` is
an Albert algebra, and let `𝔤 = ker D_c`, which is `Der(J)`, acting on `V`. Then

* `V ⊗ V = 1 ⊕ 26 ⊕ 52 ⊕ 273 ⊕ 324`,
* `Sym²V = 1 ⊕ 26 ⊕ 324`,
* `Λ²V = 52 ⊕ 273`,

all summands irreducible, `1` the trivial module, the module `26` isomorphic to `V` and `52` to the
adjoint module `𝔤`. The dimensions are different, so no two summands are isomorphic. The field is
any field of characteristic zero. -/
theorem albert_decomposition (hn : finrank k V = 26) (hJ : IsAlbert k E.J) :
    (iSupIndep (parts hB) ∧ ⨆ i, parts hB i = ⊤) ∧
    (∀ i, finrank k (parts hB i) = partDim i ∧
      LieModule.IsIrreducible k E.kerDefect (parts hB i)) ∧
    (∀ X : E.kerDefect, ∀ t ∈ line1 hB, ⁅X, t⁆ = 0) ∧
    ((Disjoint (line1 hB) (part26 hB) ∧ Disjoint (line1 hB ⊔ part26 hB) (part324 hB)) ∧
      line1 hB ⊔ part26 hB ⊔ part324 hB = symSq E.kerDefect) ∧
    (Disjoint (part52 hB) (part273 hB) ∧ part52 hB ⊔ part273 hB = altSq E.kerDefect) ∧
    (LieModule.IsIrreducible k E.kerDefect V ∧ Nonempty (V ≃ₗ⁅k, E.kerDefect⁆ part26 hB)) ∧
    Nonempty (E.kerDefect ≃ₗ⁅k, E.kerDefect⁆ part52 hB) := by
  have h0 := (isAlbert_iff_rho hB hn).1 hJ
  exact ⟨⟨iSupIndep_parts hB h0 hn, iSup_parts hB h0 hn⟩,
    fun i => ⟨finrank_parts hB h0 hn i, isIrreducible_parts hB h0 hn i⟩,
    lie_line1 hB, ⟨⟨disjoint_sym₁ hB h0 hn, disjoint_sym₂ hB h0 hn⟩, sup_sym hB h0 hn⟩,
    ⟨disjoint_alt hB h0 hn, sup_alt hB h0 hn⟩,
    ⟨isIrreducible_V hB hn h0, ⟨equivPart26 hB hn h0⟩⟩, ⟨equivPart52 hB⟩⟩

include hB in
/-- `V` is the module `V_{ω₄}` on the Albert branch. Let `K` be an algebraically closed extension of
`k`. In a split basis of `K ⊗ V` the vector `b₂` is killed by the root vectors of the 24 positive
roots, it has the weight `ω₄`, and all vectors that are killed by these root vectors are multiples
of it. (`Weyl.wt ![0, 0, 0, 1]` is `ω₄` multiplied by 2. Split bases exist by
`exists_splitBasis`.) -/
theorem top_line_V (hn : finrank k V = 26) (hJ : IsAlbert k E.J) {K : Type*} [Field K]
    [Algebra k K] [IsAlgClosed K] {b : Basis (Fin 26) K (K ⊗[k] V)}
    (h : IsSplitBasis (E.baseChange K).toMetricAlgebra b) :
    (∀ i : Fin 24, rootE (E.baseChange K) b i (b 2) = 0) ∧
    (∀ j : Fin 4, cartan (E.baseChange K) b j (b 2) =
      ((WeightFourDatum.Weyl.wt ![0, 0, 0, 1] j : K) / 2) • b 2) ∧
    ∀ u, (∀ i : Fin 24, rootE (E.baseChange K) b i u = 0) → u ∈ Submodule.span K {b 2} := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h0 := (isAlbert_iff_rho hB hn).1 hJ
  have hw : WeightFourDatum.Weyl.wt ![0, 0, 0, 1] = wtV 2 := by decide +kernel
  have hB' := baseChange_nondegenerate K hB
  have hc : ∀ u ∈ (⊤ : Submodule K (K ⊗[k] V)),
      casimir hB' (extRep K LinearMap.id) u = ((12 : ℤ) : K) • u := fun u _ => by
    rw [casimir_extend_of_eq K hB (N := ⊤) (fun u _ => casimir_V hB h0 hn u) u
      (by rw [Submodule.baseChange_top]; trivial), map_ofNat]
    norm_num
  have hst : Stable (E.baseChange K) (extRep K LinearMap.id) ⊤ := fun _ _ _ _ => Submodule.mem_top
  have h1 : ∀ u, IsTop (E.baseChange K) b (extRep K LinearMap.id) u →
      u ∈ Submodule.span K {b 2} := fun u hu =>
    (isScan_V h).mem_span h hB' ((isRep_id E).extend K) hst hc Submodule.mem_top hu
  have hW := weightSpan_ext (E := E) h
  have hN : (⊤ : Submodule K (K ⊗[k] V)) ≠ ⊥ := fun h2 =>
    b.ne_zero 2 ((Submodule.mem_bot K).1 (h2 ▸ Submodule.mem_top))
  obtain ⟨u, -, hu, hu1, -⟩ := exists_top h hB' ((isRep_id E).extend K) hW.1
    (fun p j => (abs_wtV_le p j).trans (by norm_num)) hN hst hW.2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (h1 u hu1)
  have h2 := (isTop_iff h _ _).1 hu1
  rw [extRep_id] at h2 h1
  refine ⟨fun i => ?_, fun j => ?_, fun u hu => h1 u ((isTop_iff h _ _).2 hu)⟩
  · have h3 := h2 i
    rw [map_smul, smul_eq_zero] at h3
    exact h3.resolve_left fun ha => hu (by rw [ha, zero_smul])
  · rw [hw]; exact cartan_apply h j 2

end AlbertModules
