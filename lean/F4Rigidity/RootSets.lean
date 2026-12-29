/-
The root count behind Lemma 11.1 of "Eiconal Algebras in Dimension Twenty-Six" for the root systems
of Mathlib: from an abstract irreducible root system over a field of characteristic zero to a root
system in a Euclidean space.

Let `P` be a finite reduced irreducible crystallographic root system and let the integers `n(a,b)`
be the pairings of the roots with the coroots. The rows `y_a = (n(a,b))_b` are vectors with real
entries, and `2⟪y_a, y_b⟫ = n(a,b) ⟪y_b, y_b⟫`, because the canonical form `∑ n(a,c) n(b,c)` of `P`
is invariant. So the `y_a` form a root system in the space that they span. The simple `y_a` are
independent, because the Cartan matrix is nondegenerate, so this space has the dimension of `P`.
If `P` is not of type `G₂`, the squared lengths have at most two values, and the larger one is twice
the smaller one.
-/
import F4Rigidity.RootCount
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.RootSystem.Finite.G2
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

namespace F4Rigidity

open Module Finset
open scoped RealInnerProductSpace

variable {ι K M N : Type*} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

section Rows

variable (P : RootPairing ι K M N) [P.IsCrystallographic]

/-- The row `(n(a,b))_b` of the integers of a root system, as a real vector. -/
noncomputable def row (a : ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun b => (P.pairingIn ℤ a b : ℝ)

/-- The canonical form `∑ n(a,c) n(b,c)` of a root system. -/
noncomputable def gram (a b : ι) : ℤ := ∑ c, P.pairingIn ℤ a c * P.pairingIn ℤ b c

omit [CharZero K] in
lemma gram_cast (a b : ι) : (gram P a b : K) = P.RootForm (P.root a) (P.root b) := by
  rw [RootPairing.rootForm_apply_apply, gram, Int.cast_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Int.cast_mul]
  simp only [RootPairing.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, eq_intCast]

omit [CharZero K] in
lemma inner_row (a b : ι) : ⟪row P a, row P b⟫ = gram P a b := by
  rw [row, row, EuclideanSpace.inner_toLp_toLp, gram, Int.cast_sum]
  simp only [dotProduct]
  exact sum_congr rfl fun c _ => by rw [Int.cast_mul]; simp [mul_comm]

lemma gram_pos (a : ι) : 0 < gram P a a := by
  have h : 0 < P.pairingIn ℤ a a * P.pairingIn ℤ a a := by
    rw [P.pairingIn_same ℤ]; norm_num
  exact h.trans_le (single_le_sum (f := fun c => P.pairingIn ℤ a c * P.pairingIn ℤ a c)
    (fun c _ => mul_self_nonneg _) (mem_univ a))

/-- `2 (a,b) = n(a,b) (b,b)`. -/
lemma two_mul_gram [P.IsReduced] (a b : ι) :
    2 * gram P a b = P.pairingIn ℤ a b * gram P b b := by
  have h := (P.toInvariantForm).two_mul_apply_root_root a b
  simp only [RootPairing.toInvariantForm_form, ← gram_cast, ← P.algebraMap_pairingIn ℤ,
    eq_intCast] at h
  exact_mod_cast h

omit [Fintype ι] in
lemma pairingIn_reflection (a b c : ι) : P.pairingIn ℤ (P.reflectionPerm b a) c =
    P.pairingIn ℤ a c - P.pairingIn ℤ a b * P.pairingIn ℤ b c := by
  have h : P.pairing (P.reflectionPerm b a) c = P.pairing a c - P.pairing a b * P.pairing b c := by
    have h : P.toLinearMap (P.root (P.reflectionPerm b a)) (P.coroot c) =
        P.toLinearMap (P.root a - P.pairing a b • P.root b) (P.coroot c) := by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply]
      rfl
    refine h.trans ?_
    simp
  simp only [← P.algebraMap_pairingIn ℤ, eq_intCast] at h
  exact_mod_cast h

end Rows

variable (P : RootPairing ι K M N) [P.IsRootSystem]

omit [Fintype ι] in
/-- The rows span a space of the dimension of the root system. -/
theorem finrank_span_row [Finite ι] [P.IsCrystallographic] [P.IsReduced] :
    finrank ℝ (Submodule.span ℝ (Set.range (row P))) = finrank K M := by
  classical
  let _ := Fintype.ofFinite ι
  let b : P.Base := P.nonempty_base.some
  have hli : LinearIndependent ℝ fun i : b.support => row P i := by
    have h1 : (b.cartanMatrix.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      have h2 : b.cartanMatrix.det ≠ 0 := b.cartanMatrix_nondegenerate.det_ne_zero
      have h3 := (Int.castRingHom ℝ).map_det b.cartanMatrix
      rw [RingHom.mapMatrix_apply] at h3
      change (b.cartanMatrix.map (Int.castRingHom ℝ)).det ≠ 0
      rw [← h3]
      exact Int.cast_ne_zero.2 h2
    have h2 := Matrix.linearIndependent_rows_of_det_ne_zero h1
    let f : EuclideanSpace ℝ ι →ₗ[ℝ] (b.support → ℝ) :=
      { toFun := fun v i => v i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearIndependent.of_comp f h2
  have hspan : Submodule.span ℝ (Set.range (row P)) =
      Submodule.span ℝ (Set.range fun i : b.support => row P i) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨a, rfl⟩
      obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int a
      have h : row P a = ∑ j ∈ b.support, (f j : ℝ) • row P j := by
        ext c
        have h1 : P.pairing a c = ∑ j ∈ b.support, f j * P.pairing j c := by
          rw [RootPairing.pairing, RootPairing.root', hf, map_sum, LinearMap.sum_apply]
          refine sum_congr rfl fun j _ => ?_
          rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
          rfl
        simp only [← P.algebraMap_pairingIn ℤ, eq_intCast] at h1
        have h2 : P.pairingIn ℤ a c = ∑ j ∈ b.support, f j * P.pairingIn ℤ j c := by
          exact_mod_cast h1
        simp only [row, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        exact_mod_cast h2
      rw [h]
      exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  rw [hspan, finrank_span_eq_card hli, finrank_eq_card_basis b.toWeightBasis]

variable [P.IsNotG2]

omit [P.IsRootSystem] in
/-- The squared lengths have at most two values, and the larger one is twice the smaller one. -/
lemma gram_eq_or (i j : ι) : gram P i i = gram P j j ∨ gram P i i = 2 * gram P j j ∨
    gram P j j = 2 * gram P i i := by
  obtain ⟨j', h1, h2⟩ := P.exists_form_eq_form_and_form_ne_zero P.toInvariantForm i j
  simp only [RootPairing.toInvariantForm_form, ← gram_cast] at h1 h2
  have h1' : gram P j' j' = gram P j j := by exact_mod_cast h1
  have h2' : gram P i j' ≠ 0 := by exact_mod_cast h2
  rw [← h1']
  have e1 := two_mul_gram P i j'
  have e2 := two_mul_gram P j' i
  rw [show gram P j' i = gram P i j' from sum_congr rfl fun _ _ => mul_comm _ _] at e2
  have m1 := RootPairing.IsNotG2.pairingIn_mem_zero_one_two (P := P) i j'
  have m2 := RootPairing.IsNotG2.pairingIn_mem_zero_one_two (P := P) j' i
  have q1 := gram_pos P i
  have q2 := gram_pos P j'
  have m3 : P.pairingIn ℤ i j' ≠ 0 := fun h => by rw [h] at e1; omega
  have m4 : P.pairingIn ℤ j' i ≠ 0 := fun h => by rw [h] at e2; omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m1 m2
  rcases m1 with m | m | m | m | m <;> rcases m2 with m' | m' | m' | m' | m' <;>
    rw [m] at e1 m3 <;> rw [m'] at e2 m4 <;> omega

/-- Every irreducible root system that is not of type `G₂` gives a `RootSet` with the same integers
and the same rank. -/
theorem exists_rootSet : ∃ (E : Submodule ℝ (EuclideanSpace ℝ ι)) (R : RootSet ι E),
    finrank ℝ E = finrank K M ∧ ∀ i j, R.n i j = P.pairingIn ℤ i j := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := RootPairing.IsRootSystem.span_root_eq_top (P := P)
    rw [Set.range_eq_empty, Submodule.span_empty] at h1
    have := RootPairing.IsIrreducible.nontrivial P
    exact bot_ne_top h1
  obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ (fun j => gram P j j) univ_nonempty
  set m := gram P j₀ j₀ with hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast gram_pos P j₀
  let c : ℝ := √(2 / m)
  have hc2 : c * c = 2 / m := Real.mul_self_sqrt (by positivity)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hc2
    exact (div_pos two_pos hm0).ne hc2
  let E := Submodule.span ℝ (Set.range (row P))
  let y : ι → E := fun i => ⟨c • row P i, E.smul_mem c (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hin : ∀ i j, ⟪y i, y j⟫ = 2 / m * gram P i j := fun i j => by
    rw [Submodule.coe_inner, real_inner_smul_left, real_inner_smul_right, inner_row, ← hc2]
    ring
  have hrow : ∀ i j k, row P (P.reflectionPerm j i) k = (row P i -
      (P.pairingIn ℤ i j : ℝ) • row P j) k := fun i j k => by
    simp [row, pairingIn_reflection]
  refine ⟨E, ⟨y, fun i j => P.pairingIn ℤ i j, fun j i => P.reflectionPerm j i, ?_, ?_, ?_, ?_, ?_,
    ⟨j₀, ?_⟩, ?_⟩, finrank_span_row P, fun i j => rfl⟩
  · intro i j hij
    have h1 : c • row P i = c • row P j := congrArg Subtype.val hij
    have h2 := smul_right_injective _ hc0 h1
    refine P.nonempty_base.some.injective_pairingIn (funext fun k => ?_)
    have h3 : (row P i) k = (row P j) k := by rw [h2]
    simp only [row] at h3
    exact_mod_cast h3
  · refine Submodule.map_injective_of_injective E.injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      exact (y i).2
    · rintro _ ⟨i, rfl⟩
      have h1 : row P i = c⁻¹ • c • row P i := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro i j
    rw [hin, hin]
    have h1 : (2 : ℝ) * gram P i j = P.pairingIn ℤ i j * gram P j j := by
      exact_mod_cast two_mul_gram P i j
    linear_combination (-2 / (m : ℝ)) * h1
  · intro i j
    refine Subtype.ext ?_
    ext k
    have h1 := hrow i j k
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1
    simp only [y, Submodule.coe_sub, Submodule.coe_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, h1]
    ring
  · intro i
    rw [hin]
    have h1 := hj₀ i (mem_univ i)
    have h2 := gram_pos P i
    rcases gram_eq_or P i j₀ with h | h | h
    · right
      rw [h, div_mul_cancel₀ _ hm0.ne']
    · omega
    · left
      have h3 : (m : ℝ) = 2 * gram P i i := by exact_mod_cast h
      rw [h3] at hm0 ⊢
      field_simp
  · rw [hin, div_mul_cancel₀ _ hm0.ne']
  · intro A hA h
    have h0 : ∀ i ∈ A, ∀ j ∉ A, P.pairing j i = 0 := fun i hi j hj => by
      have h1 := h i hi j hj
      have h2 : (gram P i j : ℝ) = 0 :=
        (mul_eq_zero.1 ((hin i j).symm.trans h1)).resolve_left (by positivity)
      have h3 : gram P j i = 0 := by
        rw [show gram P j i = gram P i j from sum_congr rfl fun _ _ => mul_comm _ _]
        exact_mod_cast h2
      have h4 := two_mul_gram P j i
      rw [h3, mul_zero] at h4
      have h5 := (mul_eq_zero.1 h4.symm).resolve_right (gram_pos P i).ne'
      rw [← P.algebraMap_pairingIn ℤ, h5, map_zero]
    have htop := P.span_root_image_eq_top_of_forall_orthogonal A hA fun j hj i hi => by
      have : j ∉ A := fun h' => hj (Submodule.subset_span ⟨j, h', rfl⟩)
      exact P.isOrthogonal_iff_pairing_eq_zero.2 (h0 i hi j this)
    by_contra hne
    obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem A).1 hne
    have h1 : Submodule.span K (P.root '' A) ≤ LinearMap.ker (P.coroot' j) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, RootPairing.root_coroot'_eq_pairing]
      exact P.pairing_eq_zero_iff.1 (h0 i hi j hj)
    rw [htop, top_le_iff] at h1
    have h2 : P.root j ∈ LinearMap.ker (P.coroot' j) := by rw [h1]; trivial
    rw [LinearMap.mem_ker, RootPairing.root_coroot'_eq_pairing, P.pairing_same] at h2
    exact two_ne_zero h2

end F4Rigidity
