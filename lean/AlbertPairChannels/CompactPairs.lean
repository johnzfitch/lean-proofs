/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 3.1 in full: for a compact group `G` and a finite-dimensional real `G`-module `W` the
spaces `Hom_G(W ⊗ W ⊗ W, W)`, `End_G(W ⊗ W)` and `(W ⊗ W ⊗ W ⊗ W)^G` are isomorphic, `W ⊗ W` is a
sum of irreducible constituents `R` with multiplicities `m_R`, `End_G(W ⊗ W)` is the product of
the matrix algebras `M_{m_R}(End_G(R))`, and each `End_G(R)` is `ℝ`, `ℂ` or `ℍ`.

An invariant inner product is the mean of an inner product over the group. The constituents are
the isotypic components of Mathlib's theory of semisimple modules over the group algebra. That
`End_G(R)` is `ℝ`, `ℂ` or `ℍ` is Frobenius' theorem; the proof given here uses that the adjoint of
an equivariant map is equivariant, so that every equivariant map is the sum of a real number and a
skew map whose square is a real number `≤ 0`.
-/
import AlbertPairChannels.Centralizer
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RingTheory.SimpleModule.Isotypic

namespace AlbertPairChannels

open Representation TensorProduct Finset
open scoped RealInnerProductSpace MonoidAlgebra Quaternion

variable {G : Type*} [Group G]

/-! ### Compact groups -/

section compact

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {W : Type*} [AddCommGroup W]
  [Module ℝ W] [FiniteDimensional ℝ W]

/-- A continuous representation of a compact group on a finite-dimensional real vector space has an
invariant inner product: the mean over the group of any inner product. Continuity is the
continuity of the matrix coefficients. -/
theorem exists_invariant_inner (ρ : Representation ℝ G W)
    (hρ : ∀ (φ : Module.Dual ℝ W) (x : W), Continuous fun g => φ (ρ g x)) :
    ∃ c : InnerProductSpace.Core ℝ W, ∀ g x y, c.inner (ρ g x) (ρ g y) = c.inner x y := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : MeasureTheory.Measure G := MeasureTheory.Measure.haar
  let b := Module.finBasis ℝ W
  let F : W → W → G → ℝ := fun x y g => ∑ i, b.repr (ρ g⁻¹ x) i * b.repr (ρ g⁻¹ y) i
  have hF : ∀ x y, Continuous (F x y) := fun x y => by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((hρ (b.coord i) x).comp continuous_inv).mul ((hρ (b.coord i) y).comp continuous_inv)
  have hI : ∀ x y, MeasureTheory.Integrable (F x y) μ := fun x y =>
    (hF x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos : ∀ x g, 0 ≤ F x x g := fun x g => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  let c : InnerProductSpace.Core ℝ W :=
    { inner := fun x y => ∫ g, F x y g ∂μ
      conj_inner_symm := fun x y => by
        refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      re_inner_nonneg := fun x => MeasureTheory.integral_nonneg fun g => hpos x g
      add_left := fun x y z => by
        rw [← MeasureTheory.integral_add (hI x z) (hI y z)]
        refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))
        simp only [F, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
      smul_left := fun x y r => by
        rw [conj_trivial, ← MeasureTheory.integral_const_mul]
        refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))
        simp only [F, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
      definite := fun x hx => by
        by_contra h0
        have h1 : F x x 1 ≠ 0 := by
          intro h1
          simp only [F, inv_one, map_one, Module.End.one_apply] at h1
          rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h1
          refine h0 (b.repr.injective (Finsupp.ext fun i => ?_))
          rw [map_zero, Finsupp.zero_apply]
          exact mul_self_eq_zero.1 (h1 i (Finset.mem_univ i))
        exact ((hF x x).integral_pos_of_hasCompactSupport_nonneg_nonzero
          (HasCompactSupport.of_compactSpace _) (hpos x) h1).ne' hx }
  refine ⟨c, fun h x y => ?_⟩
  change ∫ g, F (ρ h x) (ρ h y) g ∂μ = ∫ g, F x y g ∂μ
  rw [← MeasureTheory.integral_mul_left_eq_self (F x y) h⁻¹]
  refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))
  simp only [F, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

end compact
/-! ### Complete reducibility -/

section decomposition

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {π : Representation ℝ G M}

lemma rho_eq_smul (g : G) (x : π.asModule) :
    π g x = (MonoidAlgebra.single g (1 : ℝ) • x : π.asModule) := by
  rw [Representation.single_smul, one_smul]; rfl

lemma smul_eq_smul (r : ℝ) (x : π.asModule) :
    r • x = (algebraMap ℝ ℝ[G] r • x : π.asModule) := (algebraMap_smul _ _ _).symm

/-- A submodule over the group algebra, as a representation, is the same module. -/
def ofSubmoduleEquiv (N : Submodule ℝ[G] π.asModule) :
    (Subrepresentation.ofSubmodule' N).toRepresentation.asModule ≃ₗ[ℝ[G]] N where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp only [zero_smul]; rfl
    | add a b ha hb =>
      rw [RingHom.id_apply] at ha hb ⊢
      rw [add_smul, add_smul, ← ha, ← hb]; rfl
    | single g a =>
      rw [Representation.single_smul, RingHom.id_apply]
      apply Subtype.ext
      exact (Representation.single_smul (ρ := π) a g x.1).symm

/-- A semisimple finite-dimensional representation is a sum of pairwise non-isomorphic irreducible
subrepresentations with multiplicities. -/
theorem exists_multRep [FiniteDimensional ℝ M] (hπ : IsSemisimpleRepresentation π) :
    ∃ (n : ℕ) (S : Fin n → Subrepresentation π) (m : Fin n → ℕ),
      (∀ i, (S i).toRepresentation.IsIrreducible) ∧
      (∀ i j, i ≠ j → IsEmpty ((S i).toRepresentation.Equiv (S j).toRepresentation)) ∧
      (∀ i, m i ≠ 0) ∧ Nonempty (π.Equiv (multRep (fun i => (S i).toRepresentation) m)) := by
  classical
  have h1 : IsSemisimpleModule ℝ[G] π.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule π).1 hπ
  have h2 : Module.Finite ℝ[G] π.asModule := Module.Finite.of_restrictScalars_finite ℝ _ _
  let C := isotypicComponents ℝ[G] π.asModule
  have hs : ∀ c : C, ∃ (d : ℕ) (_ : NeZero d) (S : Submodule ℝ[G] π.asModule), S ≤ c.1 ∧
      IsSimpleModule ℝ[G] S ∧ Nonempty (c.1 ≃ₗ[ℝ[G]] Fin d → S) := fun c => by
    obtain ⟨d, hd, S, h⟩ := (IsIsotypic.isotypicComponents c.2).submodule_linearEquiv_fun
    exact ⟨d, hd, S, h⟩
  choose d hd S hle hS e using hs
  have hint : DirectSum.IsInternal fun c : C => c.1 :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((sSupIndep_iff _).1 (sSupIndep_isotypicComponents _ _))
      (by rw [← sSup_eq_iSup']; exact sSup_isotypicComponents _ _)
  have : Finite C := inferInstance
  have := Fintype.ofFinite C
  let E : π.asModule ≃ₗ[ℝ[G]] ∀ c : C, c.1 :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun c : C => c.1) hint).symm.trans
      (DirectSum.linearEquivFunOnFintype ℝ[G] C fun c => c.1)
  let q : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let E' : π.asModule ≃ₗ[ℝ[G]] ∀ i, Fin (d (q i)) → S (q i) :=
    (E.trans (LinearEquiv.piCongrRight fun c => (e c).some)).trans
      (LinearEquiv.piCongrLeft' ℝ[G] (fun c => Fin (d c) → S c) q.symm)
  refine ⟨Fintype.card C, fun i => Subrepresentation.ofSubmodule' (S (q i)), fun i => d (q i),
    fun i => ?_, fun i j hij => ⟨fun f => hij (q.injective (Subtype.ext ?_))⟩,
    fun i => (hd _).out, ⟨?_⟩⟩
  · rw [irreducible_iff_isSimpleModule_asModule]
    have := hS (q i)
    exact IsSimpleModule.congr (ofSubmoduleEquiv _)
  · have hi := hS (q i)
    have hj := hS (q j)
    rw [eq_isotypicComponent_of_le (q i).2 (hle (q i)), eq_isotypicComponent_of_le (q j).2
      (hle (q j))]
    let F := IntertwiningMap.equivLinearMapAsModule _ _ f.toIntertwiningMap
    have hF : Function.Bijective F := f.bijective
    exact (((ofSubmoduleEquiv _).symm.trans (LinearEquiv.ofBijective F hF)).trans
      (ofSubmoduleEquiv _)).isotypicComponent_eq
  · refine Representation.Equiv.mk
      { toFun := fun x i k => ⟨(E' x i k).1, (E' x i k).2⟩
        invFun := fun x => E'.symm fun i k => ⟨(x i k).1, (x i k).2⟩
        left_inv := fun x => E'.symm_apply_apply x
        right_inv := fun x => by
          funext i k
          exact Subtype.ext (congrArg (fun t => (t i k).1) (E'.apply_symm_apply _))
        map_add' := fun x y => by
          funext i k
          exact Subtype.ext (congrArg (fun t => (t i k).1) (E'.map_add x y))
        map_smul' := fun r x => by
          funext i k
          apply Subtype.ext
          have h := congrArg (fun t => (t i k).1)
            (E'.map_smul (algebraMap ℝ ℝ[G] r) (π.asModuleEquiv.symm x))
          have h3 := congrArg E' (smul_eq_smul (π := π) r x).symm
          exact (congrArg (fun t => (t i k).1) h3.symm).trans
            (h.trans (smul_eq_smul r _).symm) } fun g => LinearMap.ext fun x => ?_
    funext i k
    apply Subtype.ext
    have h := congrArg (fun t => (t i k).1)
      (E'.map_smul (MonoidAlgebra.single g (1 : ℝ)) (π.asModuleEquiv.symm x))
    have h3 := congrArg E' (rho_eq_smul (π := π) g x).symm
    exact (congrArg (fun t => (t i k).1) h3.symm).trans (h.trans (rho_eq_smul g _).symm)

end decomposition
/-! ### The endomorphism algebra of an irreducible representation -/

section frobenius

/-- Frobenius' theorem in the form that is used here: let `D` be a real algebra without zero
divisors, and `I` a subspace such that every element is the sum of a real number and an element of
`I`, the squares of the elements of `I` are real and not positive, and the product of two
anticommuting elements of `I` is in `I`. Then `D` is `ℝ`, `ℂ` or `ℍ`. -/
lemma frobenius {D : Type*} [Ring D] [Algebra ℝ D] [NoZeroDivisors D] [Nontrivial D]
    (I : Submodule ℝ D) (h1 : ∀ d : D, ∃ r : ℝ, d - algebraMap ℝ D r ∈ I)
    (h2 : ∀ d ∈ I, ∃ r : ℝ, 0 ≤ r ∧ d * d = -algebraMap ℝ D r)
    (h3 : ∀ d ∈ I, ∀ e ∈ I, d * e = -(e * d) → d * e ∈ I) :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] ℍ[ℝ]) := by
  -- the anticommutator of two elements of `I` is real
  have h4 : ∀ d ∈ I, ∀ e ∈ I, ∃ r : ℝ, d * e + e * d = algebraMap ℝ D r := fun d hd e he => by
    obtain ⟨r, -, hr⟩ := h2 d hd
    obtain ⟨s, -, hs⟩ := h2 e he
    obtain ⟨t, -, ht⟩ := h2 (d + e) (I.add_mem hd he)
    refine ⟨-t + r + s, ?_⟩
    rw [map_add, map_add, map_neg, ← ht]
    have : (d + e) * (d + e) = d * d + (d * e + e * d) + e * e := by noncomm_ring
    rw [this, hr, hs]; abel
  -- a nonzero element of `I` can be scaled to square `-1`
  have h5 : ∀ d ∈ I, d ≠ 0 → ∃ r : ℝ, r ≠ 0 ∧ (r • d) * (r • d) = -1 := fun d hd h0 => by
    obtain ⟨r, hr0, hr⟩ := h2 d hd
    have hr1 : r ≠ 0 := fun h => by
      rw [h, map_zero, neg_zero] at hr; exact h0 (mul_self_eq_zero.1 hr)
    have hr2 : 0 < r := lt_of_le_of_ne hr0 hr1.symm
    have hs : √r ≠ 0 := (Real.sqrt_pos.2 hr2).ne'
    refine ⟨(√r)⁻¹, inv_ne_zero hs, ?_⟩
    rw [smul_mul_smul_comm, hr, ← mul_inv, Real.mul_self_sqrt hr0, smul_neg,
      Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hr1, one_smul]
  by_cases hI : I = ⊥
  · left
    refine ⟨(AlgEquiv.ofBijective (Algebra.ofId ℝ D) 
      ⟨(algebraMap ℝ D).injective, fun d => ?_⟩).symm⟩
    obtain ⟨r, hr⟩ := h1 d
    rw [hI, Submodule.mem_bot, sub_eq_zero] at hr
    exact ⟨r, hr.symm⟩
  right
  obtain ⟨i', hi', hi0⟩ := I.ne_bot_iff.1 hI
  obtain ⟨r, hr, hi2⟩ := h5 i' hi' hi0
  obtain ⟨i, hi⟩ : ∃ i, i = r • i' := ⟨_, rfl⟩
  rw [← hi] at hi2
  have hiI : i ∈ I := hi ▸ I.smul_mem _ hi'
  by_cases hsp : ∀ d ∈ I, ∃ s : ℝ, d = s • i
  · left
    refine ⟨(AlgEquiv.ofBijective (Complex.lift ⟨i, hi2⟩)
      ⟨(Complex.lift ⟨i, hi2⟩).toRingHom.injective, fun d => ?_⟩).symm⟩
    obtain ⟨r, hr⟩ := h1 d
    obtain ⟨s, hs⟩ := hsp _ hr
    refine ⟨⟨r, s⟩, ?_⟩
    rw [Complex.lift_apply, Complex.liftAux_apply, ← hs]; abel
  right
  push Not at hsp
  obtain ⟨j', hj', hj0⟩ := hsp
  obtain ⟨s, hs⟩ := h4 i hiI j' hj'
  obtain ⟨t, ht, hj2⟩ := h5 (j' + (s / 2) • i) (I.add_mem hj' (I.smul_mem _ hiI)) (fun h => by
    refine hj0 (-(s / 2)) ?_
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)
  obtain ⟨j, hj⟩ : ∃ j, j = t • (j' + (s / 2) • i) := ⟨_, rfl⟩
  rw [← hj] at hj2
  have hjI : j ∈ I := hj ▸ I.smul_mem _ (I.add_mem hj' (I.smul_mem _ hiI))
  rw [Algebra.algebraMap_eq_smul_one] at hs
  have hij : j * i = -(i * j) := by
    have e1 : j' * i = s • 1 - i * j' := by rw [← hs]; abel
    rw [hj, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hi2, e1]
    module
  have hkI : i * j ∈ I := h3 i hiI j hjI (by rw [hij, neg_neg])
  have hi0 : i ≠ 0 := fun h => by
    rw [h, mul_zero] at hi2; exact one_ne_zero (neg_eq_zero.1 hi2.symm)
  have hj0 : j ≠ 0 := fun h => by
    rw [h, mul_zero] at hj2; exact one_ne_zero (neg_eq_zero.1 hj2.symm)
  have hki : i * j * i = j := by
    rw [mul_assoc, hij, mul_neg, ← mul_assoc, hi2, neg_one_mul, neg_neg]
  have hkj : i * j * j = -i := by rw [mul_assoc, hj2, mul_neg_one]
  have hik : i * (i * j) = -j := by rw [← mul_assoc, hi2, neg_one_mul]
  have hjk : j * (i * j) = i := by rw [← mul_assoc, hij, neg_mul, hkj, neg_neg]
  have hkk : i * j * (i * j) = -1 := by rw [← mul_assoc, hki, hj2]
  -- an element of `I` that anticommutes with `i`, `j` and `ij` is zero
  have h6 : ∀ d : D, d * i = -(i * d) → d * j = -(j * d) → d * (i * j) = -(i * j * d) →
      d = 0 := by
    intro d e1 e2 e3
    have e4 : d * (i * j) = i * j * d := by
      rw [← mul_assoc, e1, neg_mul, mul_assoc, e2, mul_neg, neg_neg, mul_assoc]
    have e5 : (2 : ℝ) • (d * (i * j)) = 0 := by
      rw [two_smul]; nth_rw 1 [e3]; rw [e4, neg_add_cancel]
    exact (mul_eq_zero.1 ((smul_eq_zero.1 e5).resolve_left two_ne_zero)).resolve_right
      (mul_ne_zero hi0 hj0)
  have h7 : ∀ d ∈ I, ∃ a b c : ℝ, d = a • i + b • j + c • (i * j) := fun d hd => by
    obtain ⟨a, ha⟩ := h4 d hd i hiI
    obtain ⟨b, hb⟩ := h4 d hd j hjI
    obtain ⟨c, hc⟩ := h4 d hd _ hkI
    rw [Algebra.algebraMap_eq_smul_one] at ha hb hc
    have ha' : d * i = a • 1 - i * d := by rw [← ha]; abel
    have hb' : d * j = b • 1 - j * d := by rw [← hb]; abel
    have hc' : d * (i * j) = c • 1 - i * j * d := by rw [← hc]; abel
    refine ⟨-(a / 2), -(b / 2), -(c / 2), ?_⟩
    rw [← sub_eq_zero]
    refine h6 _ ?_ ?_ ?_
    · simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, hi2, hij, hki,
        hik, ha']
      module
    · simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, hj2, hij, hkj,
        hjk, hb']
      module
    · simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, hki, hik, hkj,
        hjk, hkk, hc']
      module
  let q : QuaternionAlgebra.Basis D (-1 : ℝ) 0 (-1) :=
    { i := i, j := j, k := i * j
      i_mul_i := by rw [hi2]; module
      j_mul_j := by rw [hj2]; module
      i_mul_j := rfl
      j_mul_i := by rw [hij]; module }
  refine ⟨(AlgEquiv.ofBijective (q.liftHom : ℍ[ℝ] →ₐ[ℝ] D)
    ⟨RingHom.injective (q.liftHom : ℍ[ℝ] →ₐ[ℝ] D).toRingHom, fun d => ?_⟩).symm⟩
  obtain ⟨r, hr⟩ := h1 d
  obtain ⟨a, b, c, habc⟩ := h7 _ hr
  refine ⟨⟨r, a, b, c⟩, ?_⟩
  rw [QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift]
  rw [sub_eq_iff_eq_add'] at habc
  rw [habc]; abel

/-- The ring structure of the equivariant endomorphisms. -/
abbrev interRing {U : Type*} [AddCommGroup U] [Module ℝ U] (σ : Representation ℝ G U) :
    Ring (IntertwiningMap σ σ) :=
  { (inferInstance : Semiring (IntertwiningMap σ σ)),
    (inferInstance : AddCommGroup (IntertwiningMap σ σ)) with }

/-- The endomorphism algebra of an irreducible orthogonal representation is `ℝ`, `ℂ` or `ℍ`. -/
theorem end_irreducible {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (σ : Representation ℝ G U) (hσ : IsOrtho σ) [σ.IsIrreducible] :
    Nonempty (IntertwiningMap σ σ ≃ₐ[ℝ] ℝ) ∨ Nonempty (IntertwiningMap σ σ ≃ₐ[ℝ] ℂ) ∨
      Nonempty (IntertwiningMap σ σ ≃ₐ[ℝ] ℍ[ℝ]) := by
  have hbij : ∀ f : IntertwiningMap σ σ, f ≠ 0 → Function.Bijective f := fun f hf =>
    (IsIrreducible.bijective_or_eq_zero f).resolve_right hf
  have hnt : Nontrivial U := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact bot_ne_top (α := Subrepresentation σ) (SetLike.ext fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _))
  have : Nontrivial (IntertwiningMap σ σ) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : U)
    exact ⟨1, 0, fun h => hx (congrArg (fun f : IntertwiningMap σ σ => f x) h)⟩
  have : NoZeroDivisors (IntertwiningMap σ σ) := ⟨fun {f g} h => by
    by_contra h'
    push Not at h'
    obtain ⟨x, hx⟩ := exists_ne (0 : U)
    have h1 := congrArg (fun f : IntertwiningMap σ σ => f x) h
    have h2 : f (g x) = f 0 := h1.trans (map_zero f).symm
    exact hx ((hbij g h'.2).1 (((hbij f h'.1).1 h2).trans (map_zero g).symm))⟩
  -- the adjoint of an equivariant map is equivariant
  have hadj : ∀ f : IntertwiningMap σ σ, ∃ f' : IntertwiningMap σ σ,
      ∀ x y, ⟪f' x, y⟫ = ⟪x, f y⟫ := fun f => by
    refine ⟨⟨LinearMap.adjoint f.toLinearMap, fun g => LinearMap.ext fun x =>
      ext_inner_right ℝ fun y => ?_⟩, fun x y => LinearMap.adjoint_inner_left _ _ _⟩
    have h1 : ⟪x, σ g⁻¹ (f y)⟫ = ⟪σ g x, f y⟫ := by
      rw [real_inner_comm, hσ.inv_left, real_inner_comm]
    have h2 : σ g⁻¹ (f y) = f (σ g⁻¹ y) := (IntertwiningMap.isIntertwining σ σ f g⁻¹ y).symm
    have h3 : ⟪σ g (LinearMap.adjoint f.toLinearMap x), y⟫ =
        ⟪LinearMap.adjoint f.toLinearMap x, σ g⁻¹ y⟫ := by
      rw [real_inner_comm, ← hσ.inv_left, real_inner_comm]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left, h3,
      LinearMap.adjoint_inner_left]
    exact h1.symm.trans (congrArg (fun z => ⟪x, z⟫) h2)
  -- a symmetric equivariant map is a real number
  have hsym : ∀ f : IntertwiningMap σ σ, (∀ x y, ⟪f x, y⟫ = ⟪x, f y⟫) →
      ∃ r : ℝ, f = algebraMap ℝ _ r := fun f hf => by
    have h1 : f.toLinearMap.IsSymmetric := fun x y => hf x y
    obtain ⟨r, hr⟩ : ∃ r : ℝ, Module.End.HasEigenvalue f.toLinearMap r :=
      ⟨_, h1.hasEigenvalue_iSup_of_finiteDimensional⟩
    obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
    refine ⟨r, sub_eq_zero.1 (by_contra fun h0 => hv.2 ((hbij _ h0).1 ?_))⟩
    rw [map_zero, IntertwiningMap.algebraMap_apply]
    exact sub_eq_zero.2 hv.apply_eq_smul
  obtain ⟨x0, hx0⟩ := exists_ne (0 : U)
  let := interRing σ
  refine frobenius (D := IntertwiningMap σ σ)
    { carrier := {f | ∀ x y, ⟪f x, y⟫ = -⟪x, f y⟫}
      zero_mem' := fun x y => by simp
      add_mem' := fun {f g} hf hg x y => by
        simp only [IntertwiningMap.coe_add, Pi.add_apply, inner_add_left, inner_add_right, hf x y,
          hg x y]
        ring
      smul_mem' := fun r f hf x y => by
        simp only [IntertwiningMap.coe_smul, Pi.smul_apply, real_inner_smul_left,
          real_inner_smul_right, hf x y]
        ring } (fun d => ?_) (fun d hd => ?_) fun d hd e he hde x y => ?_
  · obtain ⟨d', hd'⟩ := hadj d
    obtain ⟨r, hr⟩ := hsym (d + d') fun x y => by
      simp only [IntertwiningMap.coe_add, Pi.add_apply, inner_add_left, inner_add_right, hd']
      rw [real_inner_comm (d' y), hd', real_inner_comm y, add_comm]
    refine ⟨r / 2, fun x y => ?_⟩
    have h1 : d' x = r • x - d x := by
      have := congrArg (fun f : IntertwiningMap σ σ => f x) hr
      simp only [IntertwiningMap.coe_add, Pi.add_apply, IntertwiningMap.algebraMap_apply,
        IntertwiningMap.coe_smul, Pi.smul_apply] at this
      rw [eq_sub_iff_add_eq, add_comm, this]; rfl
    have h2 := hd' x y
    rw [h1, inner_sub_left, real_inner_smul_left] at h2
    simp only [IntertwiningMap.coe_sub, Pi.sub_apply, IntertwiningMap.algebraMap_apply,
      IntertwiningMap.coe_smul, Pi.smul_apply, IntertwiningMap.coe_one, id_eq, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, ← h2]
    ring
  · obtain ⟨r, hr⟩ := hsym (d * d) fun x y => by
      rw [IntertwiningMap.mul_apply, IntertwiningMap.mul_apply, hd, hd, neg_neg]
    refine ⟨-r, ?_, by rw [hr, map_neg, neg_neg]⟩
    have h1 := congrArg (fun f : IntertwiningMap σ σ => ⟪f x0, x0⟫) hr
    simp only [IntertwiningMap.mul_apply, IntertwiningMap.algebraMap_apply,
      IntertwiningMap.coe_smul, Pi.smul_apply, IntertwiningMap.coe_one, id_eq,
      real_inner_smul_left] at h1
    rw [hd (d x0) x0] at h1
    have h2 : 0 < ⟪x0, x0⟫ := real_inner_self_pos.2 hx0
    have h3 : 0 ≤ ⟪d x0, d x0⟫ := real_inner_self_nonneg
    by_contra h4
    push Not at h4
    nlinarith
  · have h1 : e (d y) = -(d (e y)) := by
      have := congrArg (fun f : IntertwiningMap σ σ => f y) hde
      simp only [IntertwiningMap.mul_apply, IntertwiningMap.coe_neg, Pi.neg_apply] at this
      rw [this, neg_neg]
    rw [IntertwiningMap.mul_apply, IntertwiningMap.mul_apply, hd, he, neg_neg, h1, inner_neg_right]

end frobenius
/-! ### Proposition 3.1 -/

section general

lemma IsOrtho.sub {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {π : Representation ℝ G X} (h : IsOrtho π) (S : Subrepresentation π) :
    IsOrtho (X := S.toSubmodule) S.toRepresentation := fun g x y => h g x y

/-- An orthogonal representation on a finite-dimensional space is semisimple. -/
lemma IsOrtho.semisimple {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {π : Representation ℝ G X} (h : IsOrtho π) :
    IsSemisimpleRepresentation π := ⟨fun S => by
  let S' : Subrepresentation π := ⟨S.toSubmoduleᗮ, fun g v hv u hu => by
    rw [← inv_inv g, real_inner_comm, h.inv_left, real_inner_comm]
    exact hv _ (S.apply_mem_toSubmodule g⁻¹ hu)⟩
  have hc : IsCompl S.toSubmodule S.toSubmoduleᗮ := Submodule.isCompl_orthogonal _
  refine ⟨S', ⟨?_, ?_⟩⟩
  · rw [disjoint_iff]
    exact Subrepresentation.toSubmodule_injective hc.inf_eq_bot
  · rw [codisjoint_iff]
    exact Subrepresentation.toSubmodule_injective hc.sup_eq_top⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {W : Type*} [AddCommGroup W]
  [Module ℝ W] [FiniteDimensional ℝ W]

/-- **Proposition 3.1, the constituents.** Let `ρ` be a continuous representation of a compact group
on a finite-dimensional real vector space `W`. Then `W ⊗ W ≅ ⨁ R^(m_R)` with finitely many pairwise
non-isomorphic irreducible `R` and `m_R ≥ 1`, and every `D_R = End_G(R)` is `ℝ`, `ℂ` or `ℍ`. -/
theorem pair_constituents (ρ : Representation ℝ G W)
    (hρ : ∀ (φ : Module.Dual ℝ W) (x : W), Continuous fun g => φ (ρ g x)) :
    ∃ (n : ℕ) (S : Fin n → Subrepresentation (ρ.tprod ρ)) (m : Fin n → ℕ),
      (∀ i, (S i).toRepresentation.IsIrreducible) ∧
      (∀ i j, i ≠ j → IsEmpty ((S i).toRepresentation.Equiv (S j).toRepresentation)) ∧
      (∀ i, m i ≠ 0) ∧ Nonempty ((ρ.tprod ρ).Equiv (multRep (fun i => (S i).toRepresentation) m)) ∧
      ∀ i, (Nonempty (IntertwiningMap (S i).toRepresentation (S i).toRepresentation ≃ₐ[ℝ] ℝ) ∨
        Nonempty (IntertwiningMap (S i).toRepresentation (S i).toRepresentation ≃ₐ[ℝ] ℂ) ∨
        Nonempty (IntertwiningMap (S i).toRepresentation (S i).toRepresentation ≃ₐ[ℝ] ℍ[ℝ])) := by
  obtain ⟨c, hc⟩ := exists_invariant_inner ρ hρ
  let : NormedAddCommGroup W := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ W := InnerProductSpace.ofCore c.toCore
  have h1 : IsOrtho ρ := hc
  have h2 : IsOrtho (ρ.tprod ρ) := h1.tprod h1
  obtain ⟨n, S, m, hS, hne, hm, he⟩ := exists_multRep h2.semisimple
  refine ⟨n, S, m, hS, hne, hm, he, fun i => ?_⟩
  have := hS i
  exact end_irreducible (U := (S i).toSubmodule) _ (h2.sub (S i))

/-- **Proposition 3.1.** Let `ρ` be a continuous representation of a compact group on a
finite-dimensional real vector space `W`, and let `W ⊗ W ≅ ⨁ R^(m_R)` with pairwise non-isomorphic
irreducible `R`. Then `Hom_G(W ⊗ W ⊗ W, W) ≅ End_G(W ⊗ W) ≅ (W ⊗ W ⊗ W ⊗ W)^G` as vector spaces,
`End_G(W ⊗ W) ≅ ∏ M_{m_R}(End_G(R))` as algebras, the dimension is `∑ m_R² dim End_G(R)`, and
`dim Hom_G(R ⊗ W, W) = m_R dim End_G(R)`. -/
theorem trilinear_centralizer (ρ : Representation ℝ G W)
    (hρ : ∀ (φ : Module.Dual ℝ W) (x : W), Continuous fun g => φ (ρ g x))
    {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)] (σ : ∀ i, Representation ℝ G (U i)) (m : ι → ℕ)
    (hσ : ∀ i, (σ i).IsIrreducible) (hne : ∀ i j, i ≠ j → IsEmpty ((σ i).Equiv (σ j)))
    (e : (ρ.tprod ρ).Equiv (multRep σ m)) :
    Nonempty (IntertwiningMap ((ρ.tprod ρ).tprod ρ) ρ ≃ₗ[ℝ]
      IntertwiningMap (ρ.tprod ρ) (ρ.tprod ρ)) ∧
    Nonempty (IntertwiningMap (ρ.tprod ρ) (ρ.tprod ρ) ≃ₗ[ℝ]
      ((ρ.tprod ρ).tprod (ρ.tprod ρ)).invariants) ∧
    Nonempty (IntertwiningMap (ρ.tprod ρ) (ρ.tprod ρ) ≃ₐ[ℝ]
      ∀ i, Matrix (Fin (m i)) (Fin (m i)) (IntertwiningMap (σ i) (σ i))) ∧
    Module.finrank ℝ (IntertwiningMap ((ρ.tprod ρ).tprod ρ) ρ) =
      ∑ i, m i ^ 2 * Module.finrank ℝ (IntertwiningMap (σ i) (σ i)) ∧
    ∀ i, Module.finrank ℝ (IntertwiningMap ((σ i).tprod ρ) ρ) =
      m i * Module.finrank ℝ (IntertwiningMap (σ i) (σ i)) := by
  classical
  obtain ⟨c, hc⟩ := exists_invariant_inner ρ hρ
  let : NormedAddCommGroup W := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ W := InnerProductSpace.ofCore c.toCore
  have h1 : IsOrtho ρ := hc
  have h0 := schur_ne hσ hne
  refine ⟨⟨homCurry (ρ.tprod ρ) ρ ρ h1⟩, ⟨homInvariants _ _ (h1.tprod h1)⟩,
    ⟨(endCongr e).trans (multEnd h0).symm⟩, ?_, fun i => ?_⟩
  · rw [(homCurry (ρ.tprod ρ) ρ ρ h1).finrank_eq, (endCongr e).toLinearEquiv.finrank_eq,
      finrank_multEnd h0]
  · rw [(homCurry (σ i) ρ ρ h1).finrank_eq, (interRight e).finrank_eq, finrank_multFrom h0]

/-- **Proposition 3.1, the multiplicity-free case.** If moreover every constituent is absolutely
irreducible, that is `End_G(R) = ℝ`, then `dim Hom_G(W ⊗ W ⊗ W, W) = ∑ m_R²`; if every `m_R` is `1`,
then `dim Hom_G(R ⊗ W, W) = 1` for every constituent, and `dim Hom_G(W ⊗ W ⊗ W, W)` is the number of
constituents. -/
theorem trilinear_multiplicity_free (ρ : Representation ℝ G W)
    (hρ : ∀ (φ : Module.Dual ℝ W) (x : W), Continuous fun g => φ (ρ g x))
    {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)] (σ : ∀ i, Representation ℝ G (U i)) (m : ι → ℕ)
    (hσ : ∀ i, (σ i).IsIrreducible) (hne : ∀ i j, i ≠ j → IsEmpty ((σ i).Equiv (σ j)))
    (e : (ρ.tprod ρ).Equiv (multRep σ m))
    (habs : ∀ i, Module.finrank ℝ (IntertwiningMap (σ i) (σ i)) = 1) :
    Module.finrank ℝ (IntertwiningMap ((ρ.tprod ρ).tprod ρ) ρ) = ∑ i, m i ^ 2 ∧
    ((∀ i, m i = 1) → (∀ i, Module.finrank ℝ (IntertwiningMap ((σ i).tprod ρ) ρ) = 1) ∧
      Module.finrank ℝ (IntertwiningMap ((ρ.tprod ρ).tprod ρ) ρ) = Fintype.card ι) := by
  obtain ⟨-, -, -, h1, h2⟩ := trilinear_centralizer ρ hρ σ m hσ hne e
  simp only [habs, mul_one] at h1 h2
  exact ⟨h1, fun hm => ⟨fun i => by rw [h2, hm], by simp [h1, hm]⟩⟩

end general

end AlbertPairChannels
