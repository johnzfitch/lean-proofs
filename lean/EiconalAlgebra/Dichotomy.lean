/-
"Eiconal Algebras in Dimension Twenty-Six", the main theorems in the words of the paper:
Theorem 5.1 (Dichotomy), Theorem 6.1 (Six ways to recognize the Albert algebra), Corollaries 7.2
and 8.2, Theorem 10.5 on the two branches, and Theorem 10.7 (The trace vector decides).

The first proof of the dichotomy in the paper uses the classification of simple Jordan algebras over
an algebraically closed field and descent. Here every statement is decided by the metric trace
vector `ρ`, as in Theorem 10.7 and in the text after Theorem 10.13: if `ρ ≠ 0` then
`J ≅ k ⊕ J_spin(W, q)` over `k`, and if `ρ = 0` then `J` is simple (`Semisimple.lean`) and
exceptional (`Exceptional.lean`). No classification theorem is used.
-/
import EiconalAlgebra.Exceptional
import EiconalAlgebra.Semisimple
import EiconalAlgebra.Spectral
import EiconalAlgebra.InvariantForms
import EiconalAlgebra.InvariantPolynomials
import EiconalAlgebra.Idempotents
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Data.List.TFAE

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra
open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-! ### The two branches -/

/-- `J` is isomorphic to `k ⊕ J_spin(W, q)` for a nondegenerate quadratic space `(W, q)` of
dimension `d` over `k`. -/
def IsSpinBranch (k : Type u) (J : Type w) [Field k] [NonUnitalNonAssocRing J] [Module k J]
    (d : ℕ) : Prop :=
  ∃ (W : Type v) (_ : AddCommGroup W) (_ : Module k W) (Q : QuadraticForm k W),
    (qform Q).Nondegenerate ∧ finrank k W = d ∧ Nonempty (JordanEquiv k J (k × JSpin Q))

/-- A direct sum of two nonzero algebras is not simple. -/
lemma not_isSimpleRing_prod {A B : Type*} [NonAssocRing A] [NonAssocRing B] [Nontrivial A]
    [Nontrivial B] : ¬ IsSimpleRing (A × B) := by
  intro hs
  let I : TwoSidedIdeal (A × B) :=
    TwoSidedIdeal.mk' {z | z.1 = 0} rfl
      (fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, Prod.fst_add] at *; rw [hx, hy, add_zero])
      (fun {x} hx => by
        simp only [Set.mem_ofPred_eq, Prod.fst_neg] at *; rw [hx, neg_zero])
      (fun {x y} hy => by
        simp only [Set.mem_ofPred_eq, Prod.fst_mul] at *; rw [hy, mul_zero])
      (fun {x y} hx => by
        simp only [Set.mem_ofPred_eq, Prod.fst_mul] at *; rw [hx, zero_mul])
  have hm : ∀ z, z ∈ I ↔ z.1 = 0 := fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  rcases eq_bot_or_eq_top I with h | h
  · have h3 : ((0, 1) : A × B) ∈ I := (hm _).2 rfl
    rw [h, TwoSidedIdeal.mem_bot] at h3
    exact one_ne_zero (congrArg Prod.snd h3)
  · have h3 : ((1, 0) : A × B) ∈ I := h ▸ TwoSidedIdeal.mem_top _
    rw [hm] at h3
    exact one_ne_zero h3

section Spin

variable {k : Type u} [Field k] [CharZero k] {J : Type w} [NonAssocCommRing J] [Module k J] {d : ℕ}

omit [CharZero k] in
/-- `k ⊕ J_spin(W, q)` is not simple. -/
theorem IsSpinBranch.not_isSimpleRing (h : IsSpinBranch.{u, v, w} k J d) : ¬ IsSimpleRing J := by
  obtain ⟨W, _, _, Q, -, -, ⟨e⟩⟩ := h
  intro hs
  exact not_isSimpleRing_prod (IsSimpleRing.of_ringEquiv e.toRingEquiv hs)

/-- `k ⊕ J_spin(W, q)` is special. -/
theorem IsSpinBranch.isSpecial (h : IsSpinBranch.{u, v, w} k J d) : IsSpecial k J := by
  obtain ⟨W, _, _, Q, -, -, ⟨e⟩⟩ := h
  exact e.isSpecial_iff.2 (isSpecial_spinBranch Q)

/-- The two branches of Theorem 5.1 are mutually exclusive. -/
theorem IsSpinBranch.not_isAlbert [IsCommJordan J] (h : IsSpinBranch.{u, v, w} k J d) :
    ¬ IsAlbert k J := fun ha => ha.exceptional h.isSpecial

end Spin

variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)

/-- If `ρ ≠ 0` and `n ≥ 3` then `J ≅ k ⊕ J_spin(W, q)` with `dim W = n - 1`. -/
theorem isSpinBranch_of_rho_ne (hn : 3 ≤ finrank k V) (hr : E.rho hB ≠ 0) :
    IsSpinBranch.{u, v} k E.J (finrank k V - 1) :=
  ⟨rhoPerp hB, inferInstance, inferInstance, rhoPerpForm hB, rhoPerpForm_nondegenerate hB hn hr,
    finrank_rhoPerp hB hr, ⟨spinBranch hB hn hr⟩⟩

/-- If `ρ = 0` and `n ≥ 17` then `J` is an Albert algebra. (In fact `n` is then 26, by
`dimensions` in `Dimensions.lean`.) -/
theorem isAlbert_of_rho_zero (hn : 17 ≤ finrank k V) (h0 : E.rho hB = 0) : IsAlbert k E.J :=
  ⟨isSimpleRing_of_rho hB h0 (by omega), isExceptional_of_rho hB h0 hn⟩

/-- In dimension 26, `J` is an Albert algebra if and only if `ρ = 0`. -/
theorem isAlbert_iff_rho (hn : finrank k V = 26) : IsAlbert k E.J ↔ E.rho hB = 0 := by
  refine ⟨fun h => ?_, isAlbert_of_rho_zero hB (by omega)⟩
  by_contra hr
  exact (isSpinBranch_of_rho_ne hB (by omega) hr).not_isAlbert h

/-- In dimension 26, `J ≅ k ⊕ J_spin(W, q)` with `dim W = 25` if and only if `ρ ≠ 0`. -/
theorem isSpinBranch_iff_rho (hn : finrank k V = 26) :
    IsSpinBranch.{u, v} k E.J 25 ↔ E.rho hB ≠ 0 := by
  refine ⟨fun h h0 => h.not_isAlbert ((isAlbert_iff_rho hB hn).2 h0), fun hr => ?_⟩
  have h := isSpinBranch_of_rho_ne hB (by omega) hr
  rwa [hn] at h

include hB in
/-- Theorem 5.1 (Dichotomy): let `k` have characteristic zero and let `(V, B, ⋆)` be a nondegenerate
eiconal algebra with `dim V = 26`. Then `J` is either an Albert algebra over `k` or isomorphic to
`k ⊕ J_spin(W, q)` for a nondegenerate quadratic space `(W, q)` over `k` of dimension 25, and not
both. That both cases occur is `both_branches_occur` in `AlbertModel.lean`. -/
theorem dichotomy (hn : finrank k V = 26) :
    Xor (IsAlbert k E.J) (IsSpinBranch.{u, v} k E.J 25) := by
  rw [isAlbert_iff_rho hB hn, isSpinBranch_iff_rho hB hn]
  by_cases h : E.rho hB = 0
  · exact .inl ⟨h, fun h' => h' h⟩
  · exact .inr ⟨h, h⟩

/-! ### The second branch occurs -/

/-- The sum of `d` squares. -/
def sumSquares (k : Type u) [Field k] (d : ℕ) : QuadraticForm k (Fin d → k) :=
  QuadraticMap.weightedSumSquares k fun _ => (1 : k)

omit [CharZero k] in
lemma qform_sumSquares [NeZero (6 : k)] (d : ℕ) (x y : Fin d → k) :
    qform (sumSquares k d) x y = ∑ i, x i * y i := by
  have h2 := two_ne (k := k)
  simp only [qform, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar, sumSquares, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, one_mul,
    Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring

omit [CharZero k] in
lemma sumSquares_nondegenerate [NeZero (6 : k)] (d : ℕ) :
    (qform (sumSquares k d)).Nondegenerate := by
  have key : ∀ x : Fin d → k, (∀ y, qform (sumSquares k d) x y = 0) → x = 0 := by
    intro x h
    ext i
    have h1 := h (Pi.single i 1)
    rw [qform_sumSquares] at h1
    simpa [Pi.single_apply] using h1
  exact ⟨key, fun y h => key y fun x => by rw [qform_symm]; exact h x⟩

/-- Example 5.1, second branch: for the sum of 25 squares the spin model is a nondegenerate
eiconal algebra of dimension 26 whose unitization is `k ⊕ J_spin(25)`. The paper takes `k = ℚ`. -/
theorem spin_branch_occurs (k : Type u) [Field k] [CharZero k] :
    (spinModel (sumSquares k 25)).B.Nondegenerate ∧ finrank k (k × (Fin 25 → k)) = 26 ∧
      IsSpinBranch.{u, u} k (spinModel (sumSquares k 25)).J 25 :=
  ⟨spinModel_nondegenerate _ (sumSquares_nondegenerate 25), by simp,
    ⟨Fin 25 → k, inferInstance, inferInstance, sumSquares k 25, sumSquares_nondegenerate 25,
      by simp, ⟨spinEquiv _⟩⟩⟩

/-! ### Recognition -/

section Recognition

variable (K : Type w) [Field K] [Algebra k K]

/-- The metric trace vector stays nonzero under extension of scalars. -/
lemma baseChange_rho_ne_zero (hr : E.rho hB ≠ 0) :
    (E.baseChange K).rho (baseChange_nondegenerate K hB) ≠ 0 := by
  intro h
  rw [baseChange_rho K hB] at h
  refine hr (E.toMetricAlgebra.eq_zero hB fun y => ?_)
  have h1 := congrArg (fun z => (E.baseChange K).B z (1 ⊗ₜ y)) h
  simp only [baseChange_B_tmul, mul_one, map_zero, LinearMap.zero_apply] at h1
  exact (algebraMap k K).injective (h1.trans (map_zero _).symm)

variable (E) in
/-- The isomorphism of `K ⊗ J` with the unitization of `K ⊗ V`, as an isomorphism of algebras. -/
noncomputable def baseChangeIso : JordanEquiv K (K ⊗[k] E.J) (E.baseChange K).J :=
  { E.baseChangeJ K with map_mul' := E.baseChangeJ_mul K }

include hB in
/-- If `ρ = 0` and `n ≥ 3`, `J` stays simple under every extension of scalars. -/
theorem isSimpleRing_baseChange (h0 : E.rho hB = 0) (hn : 3 ≤ finrank k V) :
    IsSimpleRing (K ⊗[k] E.J) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact IsSimpleRing.of_ringEquiv (E.baseChangeRing K).symm
    (isSimpleRing_of_rho (baseChange_nondegenerate K hB) (baseChange_rho_eq_zero K hB h0)
      (by rw [finrank_baseChange]; exact hn))

/-- The property (f) of Theorem 6.1 over an algebraically closed extension field `K`. -/
lemma peirce_iff_rho [IsAlgClosed K] (hn : finrank k V = 26) :
    (∃ p : K ⊗[k] E.J, IsPrimitive p ∧ peirceDims K p = (1, 16, 10)) ↔ E.rho hB = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hnK : finrank K (K ⊗[k] V) = 26 := by rw [finrank_baseChange, hn]
  let e := baseChangeIso E K
  constructor
  · rintro ⟨p, hp, h⟩
    by_contra hr
    refine baseChange_rho_ne_zero hB K hr (rho_zero_of_peirce (baseChange_nondegenerate K hB) hnK
      (p := e.toLinearEquiv p) (e.isPrimitive hp).2.1 ?_)
    rw [← e.peirceDims_eq] at h
    exact congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) h
  · intro h0
    obtain ⟨⟨p, hp⟩, h⟩ := peirce_of_rho_zero (baseChange_nondegenerate K hB) hnK
      (baseChange_rho_eq_zero K hB h0)
    refine ⟨e.symm.toLinearEquiv p, e.symm.isPrimitive hp, ?_⟩
    rw [e.symm.peirceDims_eq, h p hp]

/-- `dim Der(J)` is 52 for `ρ = 0` and 300 for `ρ ≠ 0`, in dimension 26. -/
theorem finrank_Der_cases (hn : finrank k V = 26) :
    (E.rho hB = 0 → finrank k (Der k E.J) = 52) ∧
      (E.rho hB ≠ 0 → finrank k (Der k E.J) = 300) := by
  refine ⟨fun h0 => ((four_rows hB h0).2.2.2 hn).1, fun hr => ?_⟩
  have h := finrank_Der_rho_ne hB (by omega) hr
  rw [hn] at h
  omega

include hB in
/-- Theorem 6.1 (Six ways to recognize the Albert algebra): for a nondegenerate eiconal
algebra with `dim V = 26` over a
field of characteristic zero the following are equivalent. (a) `J` is an Albert algebra. (b) `J` is
simple. (c) `J` is exceptional. (d) `dim Der(J) = 52`. (e) `dim (Sym² V*)^{Der(J)} = 1`. (f) Over an
algebraically closed extension field `K` some primitive idempotent of `K ⊗ J` has Peirce dimensions
`(1, 16, 10)`. (g) `Tr L_x = 0` for every `x` in `V`. The values on the other branch are in
`recognition_spin`. -/
theorem recognition [IsAlgClosed K] (hn : finrank k V = 26) :
    [IsAlbert k E.J, IsSimpleRing E.J, IsExceptional k E.J, finrank k (Der k E.J) = 52,
      finrank k (invSym2 E) = 1,
      ∃ p : K ⊗[k] E.J, IsPrimitive p ∧ peirceDims K p = (1, 16, 10),
      ∀ x, trace k V (E.L x) = 0].TFAE := by
  have hs : ∀ hr : E.rho hB ≠ 0, IsSpinBranch.{u, v} k E.J 25 :=
    fun hr => (isSpinBranch_iff_rho hB hn).2 hr
  have ha := isAlbert_iff_rho hB hn
  refine List.tfae_of_forall (b := E.rho hB = 0) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨ha, ⟨fun h => ?_, fun h => (ha.2 h).simple⟩, ⟨fun h => ?_, fun h => (ha.2 h).exceptional⟩,
    ⟨fun h => ?_, (finrank_Der_cases hB hn).1⟩,
    ⟨fun h => ?_, fun h0 => finrank_invSym2_rho_zero hB h0 (by omega)⟩, peirce_iff_rho hB K hn,
    (rho_eq_zero_iff hB).symm⟩
  · by_contra hr
    exact (hs hr).not_isSimpleRing h
  · by_contra hr
    exact h (hs hr).isSpecial
  · by_contra hr
    have := (finrank_Der_cases hB hn).2 hr
    omega
  · by_contra hr
    have := finrank_invSym2_rho_ne hB (by omega) hr
    omega

include hB in
/-- Theorem 6.1 on the branch `k ⊕ J_spin(25)`, with the values of the table in Section 10: every
item fails there. `J` is not simple and it is special, `dim Der(J) = 300`,
`dim (Sym² V*)^{Der(J)} = 2`, over an algebraically closed field the primitive idempotents have
Peirce dimensions `(1, 0, 26)` or `(1, 24, 2)` and both occur, and `Tr L_x` is not zero for all
`x`. (In the model `Tr L_{(a,u)} = 24a`, see `spinModel_trace`.) -/
theorem recognition_spin [IsAlgClosed K] (hn : finrank k V = 26)
    (hs : IsSpinBranch.{u, v} k E.J 25) :
    ¬ IsSimpleRing E.J ∧ IsSpecial k E.J ∧ finrank k (Der k E.J) = 300 ∧
      finrank k (invSym2 E) = 2 ∧
      ((∀ p : K ⊗[k] E.J, IsPrimitive p →
          peirceDims K p = (1, 0, 26) ∨ peirceDims K p = (1, 24, 2)) ∧
        (∃ p : K ⊗[k] E.J, IsPrimitive p ∧ peirceDims K p = (1, 0, 26)) ∧
        ∃ p : K ⊗[k] E.J, IsPrimitive p ∧ peirceDims K p = (1, 24, 2)) ∧
      ∃ x, trace k V (E.L x) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hr := (isSpinBranch_iff_rho hB hn).1 hs
  have hnK : finrank K (K ⊗[k] V) = 26 := by rw [finrank_baseChange, hn]
  obtain ⟨h1, ⟨p, hp, h2⟩, ⟨q, hq, h3⟩⟩ := peirce_of_rho_ne (baseChange_nondegenerate K hB) hnK
    (baseChange_rho_ne_zero hB K hr)
  let e := baseChangeIso E K
  refine ⟨hs.not_isSimpleRing, hs.isSpecial, (finrank_Der_cases hB hn).2 hr,
    finrank_invSym2_rho_ne hB (by omega) hr, ⟨fun p hp => ?_, ⟨_, e.symm.isPrimitive hp, ?_⟩,
      ⟨_, e.symm.isPrimitive hq, ?_⟩⟩, ?_⟩
  · rw [← e.peirceDims_eq]
    exact h1 _ (e.isPrimitive hp)
  · rw [e.symm.peirceDims_eq, h2]
  · rw [e.symm.peirceDims_eq, h3]
  · by_contra h
    push Not at h
    exact hr ((rho_eq_zero_iff hB).2 h)

include hB

/-- Corollary 7.2 (Central constructor): in dimension 26, `dim ker D_c = 52` implies that `J` is an
Albert algebra, `dim ker D_c = 300` implies `J ≅ k ⊕ J_spin(25)`, and no other value occurs. -/
theorem central_constructor (hn : finrank k V = 26) :
    (finrank k E.kerDefect = 52 → IsAlbert k E.J) ∧
      (finrank k E.kerDefect = 300 → IsSpinBranch.{u, v} k E.J 25) ∧
      (finrank k E.kerDefect = 52 ∨ finrank k E.kerDefect = 300) := by
  rw [← finrank_Der hB (by omega), isAlbert_iff_rho hB hn, isSpinBranch_iff_rho hB hn]
  obtain ⟨h1, h2⟩ := finrank_Der_cases hB hn
  by_cases h0 : E.rho hB = 0
  · rw [h1 h0]
    exact ⟨fun _ => h0, by norm_num, .inl rfl⟩
  · rw [h2 h0]
    exact ⟨by norm_num, fun _ => h0, .inr rfl⟩

/-- Corollary 8.2 (Curvature rank selector): in dimension 26, `J` is an Albert algebra if and only
if `rank R_* = 52`, and the only other value is 300. This is also the last sentence of
Corollary 11.6. -/
theorem curvature_rank (hn : finrank k V = 26) :
    (IsAlbert k E.J ↔ finrank k (LinearMap.range (Rstar hB)) = 52) ∧
      (finrank k (LinearMap.range (Rstar hB)) = 52 ∨
        finrank k (LinearMap.range (Rstar hB)) = 300) := by
  rw [range_Rstar hB (by omega), finrank_kerSo_eq_Der hB (by omega), isAlbert_iff_rho hB hn]
  obtain ⟨h1, h2⟩ := finrank_Der_cases hB hn
  by_cases h0 : E.rho hB = 0
  · rw [h1 h0]
    exact ⟨⟨fun _ => rfl, fun _ => h0⟩, .inl rfl⟩
  · rw [h2 h0]
    exact ⟨⟨fun h => absurd h h0, by norm_num⟩, .inr rfl⟩

/-- Proposition 9.1 on the two branches: on the Albert branch the invariant symmetric bilinear and
trilinear forms on `V` have dimension one each; on the spin branch the invariant symmetric bilinear
forms have dimension two. The algebra of invariant polynomials is in `invariant_polynomials`. -/
theorem invariant_forms (hn : finrank k V = 26) :
    (IsAlbert k E.J → finrank k (invSym2 E) = 1 ∧ finrank k (invSym3 E) = 1) ∧
      (IsSpinBranch.{u, v} k E.J 25 → finrank k (invSym2 E) = 2) := by
  rw [isAlbert_iff_rho hB hn, isSpinBranch_iff_rho hB hn]
  exact ⟨fun h0 => ⟨finrank_invSym2_rho_zero hB h0 (by omega),
    finrank_invSym3_rho_zero hB h0 (by omega)⟩, finrank_invSym2_rho_ne hB (by omega)⟩

/-- Proposition 9.1, the algebra of invariant polynomials: on the Albert branch the polynomials on
`V` that are invariant under `Der(J)` form the polynomial algebra `k[B, C]`. That is, they are
generated by `B` and `C`, and there is no polynomial relation between `B` and `C`. The polynomials
are written in the coordinates of a basis `b` of `V`. -/
theorem invariant_polynomials {ι : Type*} [Fintype ι] (b : Basis ι k V) (hn : finrank k V = 26)
    (ha : IsAlbert k E.J) :
    invPoly E b = Algebra.adjoin k {formPoly E b, cubicPoly E b} ∧
      AlgebraicIndependent k ![formPoly E b, cubicPoly E b] := by
  have h0 := (isAlbert_iff_rho hB hn).1 ha
  exact ⟨invPoly_eq_adjoin b hB h0 (by omega), algebraicIndependent_form_cubic b hB h0 (by omega)⟩

end Recognition

/-! ### The spectral constants on the two branches -/

/-- Theorem 10.5 (Spectral constants), Albert branch: `ρ = 0`, `‖c‖² = 182/3`, `Tr R_* = 78`,
`Tr(D_c* D_c) = 4914`, `R_* = (3/2) Π₅₂`, `D_c* D_c = 18 Π₂₇₃` and
`I = (1/18) D_c* D_c + (2/3) R_*`. -/
theorem spectral_albert (hn : finrank k V = 26) (ha : IsAlbert k E.J) :
    E.rho hB = 0 ∧ E.normSq hB = 182 / 3 ∧ trace k E.so (Rstar hB) = 78 ∧
      trace k E.so (DstarD hB) = 4914 ∧
      (∃ P P' : Module.End k E.so, IsOrthProj E.toMetricAlgebra P E.kerSo ∧
        IsOrthProj E.toMetricAlgebra P' (derPerp E) ∧ finrank k E.kerSo = 52 ∧
        finrank k (derPerp E) = 273 ∧ Rstar hB = (3 / 2 : k) • P ∧ DstarD hB = (18 : k) • P') ∧
      (1 : Module.End k E.so) = (1 / 18 : k) • DstarD hB + (2 / 3 : k) • Rstar hB := by
  have h0 := (isAlbert_iff_rho hB hn).1 ha
  exact ⟨h0, spectral_rho_zero hB hn h0⟩

/-- Theorem 10.5 (Spectral constants), spin branch: `B(ρ,ρ) = 96`, `‖c‖² = 38/3`, `Tr R_* = 150`,
`Tr(D_c* D_c) = 450`, `R_* = ½ Π₃₀₀`, `D_c* D_c = 18 Π₂₅` and
`I = (1/18) D_c* D_c + 2 R_*`. -/
theorem spectral_spin (hn : finrank k V = 26) (hs : IsSpinBranch.{u, v} k E.J 25) :
    E.B (E.rho hB) (E.rho hB) = 96 ∧ E.normSq hB = 38 / 3 ∧ trace k E.so (Rstar hB) = 150 ∧
      trace k E.so (DstarD hB) = 450 ∧
      (∃ P P' : Module.End k E.so, IsOrthProj E.toMetricAlgebra P E.kerSo ∧
        IsOrthProj E.toMetricAlgebra P' (derPerp E) ∧ finrank k E.kerSo = 300 ∧
        finrank k (derPerp E) = 25 ∧ Rstar hB = (1 / 2 : k) • P ∧ DstarD hB = (18 : k) • P') ∧
      (1 : Module.End k E.so) = (1 / 18 : k) • DstarD hB + (2 : k) • Rstar hB :=
  spectral_rho_ne hB hn ((isSpinBranch_iff_rho hB hn).1 hs)

/-- Corollary 10.6, last sentence: in dimension 26 the coefficient of the curvature operator decides
the branch. `R_* = (3/2) Π_{Der J}` holds exactly on the Albert branch and `R_* = ½ Π_{Der J}`
exactly on the spin branch. -/
theorem curvature_coefficient (hn : finrank k V = 26) :
    (IsAlbert k E.J ↔ Rstar hB = (3 / 2 : k) • projDer E) ∧
      (IsSpinBranch.{u, v} k E.J 25 ↔ Rstar hB = (1 / 2 : k) • projDer E) := by
  rw [isAlbert_iff_rho hB hn, isSpinBranch_iff_rho hB hn]
  have key : Rstar hB = (3 / 2 : k) • projDer E → Rstar hB = (1 / 2 : k) • projDer E → False := by
    intro h1 h2
    have h3 : projDer E = 0 := by linear_combination (norm := module) h2 - h1
    have h4 : Rstar hB = 0 := by rw [h2, h3, smul_zero]
    by_cases h0 : E.rho hB = 0
    · have h5 := (spectral_rho_zero hB hn h0).2.1
      rw [h4, map_zero] at h5
      norm_num at h5
    · have h5 := (spectral_rho_ne hB hn h0).2.2.1
      rw [h4, map_zero] at h5
      norm_num at h5
  by_cases h0 : E.rho hB = 0
  · have h1 : Rstar hB = (3 / 2 : k) • projDer E := by
      rw [(projDer_rho_zero hB h0).2, hn]; congr 1; norm_num
    exact ⟨⟨fun _ => h1, fun _ => h0⟩, ⟨fun h => absurd h0 h, fun h => (key h1 h).elim⟩⟩
  · have h1 := (projDer_rho_ne hB (by omega) h0).2
    exact ⟨⟨fun h => absurd h h0, fun h => (key h h1).elim⟩, ⟨fun _ => h1, fun _ => h0⟩⟩

/-! ### The trace vector decides -/

/-- Theorem 10.7 (The trace vector decides), case (i): `n ≥ 3` and `ρ = 0`. Then `J` is simple and
stays simple under every extension of scalars, `Der(J)` acts irreducibly on `V`, also over every
extension field, `R_* = ((n+10)/24) Π_{Der J}`, and
`dim Der(J) = 3n(n-2)/(n+10) = 3n - 36 + 360/(n+10)`. -/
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
        3 * finrank k V - 36 + 360 / ((finrank k V : ℚ) + 10) :=
  ⟨isSimpleRing_of_rho hB h0 hn, fun K _ _ => isSimpleRing_baseChange hB K h0 hn,
    irreducible hB h0 hn, fun K _ _ _ h => irreducible_baseChange hB h0 hn K h,
    (projDer_rho_zero hB h0).1, (projDer_rho_zero hB h0).2,
    finrank_Der_rho_zero' hB h0 (by omega)⟩

/-- Theorem 10.7 (The trace vector decides), case (ii): `n ≥ 3` and `ρ ≠ 0`. Then
`B(ρ,ρ) = (n-2)²/6`, `J ≅ k ⊕ J_spin(W, q)` with `W = ρ^⊥`, `q = ½ B|_W` nondegenerate and
`dim W = n - 1`, `Der(J) = so(W)` by restriction to `W`, and `R_* = ½ Π_{Der J}`. -/
theorem tracevector_ne (hn : 3 ≤ finrank k V) (hr : E.rho hB ≠ 0) :
    E.B (E.rho hB) (E.rho hB) = ((finrank k V : k) - 2) ^ 2 / 6 ∧
      Nonempty (JordanEquiv k E.J (k × JSpin (rhoPerpForm hB))) ∧
      (∀ u v : rhoPerp hB, qform (rhoPerpForm hB) u v = 2⁻¹ * E.B (u : V) (v : V)) ∧
      (qform (rhoPerpForm hB)).Nondegenerate ∧ finrank k (rhoPerp hB) = finrank k V - 1 ∧
      Nonempty (E.kerDefect ≃ₗ⁅k⁆ skewAdjointLieSubalgebra (E.B.restrict (rhoPerp hB))) ∧
      IsOrthProj E.toMetricAlgebra (projDer E) E.kerSo ∧
      Rstar hB = (1 / 2 : k) • projDer E :=
  ⟨form_rho_rho hB hn hr, ⟨spinBranch hB hn hr⟩, qform_rhoPerpForm hB,
    rhoPerpForm_nondegenerate hB hn hr, finrank_rhoPerp hB hr, ⟨kerDefectEquivSo hB hn hr⟩,
    (projDer_rho_ne hB hn hr).1, (projDer_rho_ne hB hn hr).2⟩

/-- Theorem 10.7: the two cases exclude each other as statements about `J`. For `n ≥ 3`, `J` is
simple if and only if `ρ = 0`, and `J ≅ k ⊕ J_spin(W, q)` with `dim W = n - 1` if and only if
`ρ ≠ 0`. The formula for `D_c* D_c` common to both cases is `DstarD_eq`. -/
theorem tracevector_exclusive (hn : 3 ≤ finrank k V) :
    (IsSimpleRing E.J ↔ E.rho hB = 0) ∧
      (IsSpinBranch.{u, v} k E.J (finrank k V - 1) ↔ E.rho hB ≠ 0) := by
  refine ⟨⟨fun h => ?_, fun h0 => isSimpleRing_of_rho hB h0 hn⟩, fun h h0 => ?_,
    isSpinBranch_of_rho_ne hB hn⟩
  · by_contra hr
    exact (isSpinBranch_of_rho_ne hB hn hr).not_isSimpleRing h
  · exact h.not_isSimpleRing (isSimpleRing_of_rho hB h0 hn)

end EiconalAlgebra
