/-
"Ramanujan's Completion Machine", Remark 10.2: the projection theorem. If the completions of `F`
form a nonempty closed affine subspace of a Hilbert space, then exactly one of them has minimal
norm (`existsUnique_minimal_completion`). It is the completion that is orthogonal to the invariant
elements of the module (`minimal_completion_iff`).
-/
import CompletionMachine.Cohomology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

namespace CompletionMachine

open MulOpposite

/-- The projection theorem: a nonempty complete convex set in a real inner product space has exactly
one element of minimal norm. -/
theorem existsUnique_norm_le_of_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} (hne : K.Nonempty) (hK : IsComplete K) (hc : Convex ℝ K) :
    ∃! a, a ∈ K ∧ ∀ b ∈ K, ‖a‖ ≤ ‖b‖ := by
  obtain ⟨a, ha, h⟩ := exists_norm_eq_iInf_of_complete_convex hne hK hc 0
  have hmin : ∀ b ∈ K, ‖a‖ ≤ ‖b‖ := fun b hb => by
    have h1 : ‖(0 : H) - a‖ ≤ ‖(0 : H) - b‖ := by
      rw [h]
      exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨b, hb⟩ : K)
    simpa using h1
  refine ⟨a, ⟨ha, hmin⟩, fun b ⟨hb, hb'⟩ => ?_⟩
  have hab : ‖b‖ = ‖a‖ := le_antisymm (hb' a ha) (hmin b hb)
  have hmid : ‖a‖ ≤ ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b‖ :=
    hmin _ (hc ha hb (by norm_num) (by norm_num) (by norm_num))
  rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid
  have hp := parallelogram_law_with_norm ℝ a b
  have h1 : ‖a - b‖ * ‖a - b‖ ≤ 0 := by
    have h2 : 2 * ‖a‖ ≤ ‖a + b‖ := by linarith
    have h3 := mul_self_le_mul_self (by positivity) h2
    rw [hab] at hp
    nlinarith
  have h2 : ‖a - b‖ = 0 := mul_self_eq_zero.1 (le_antisymm h1 (mul_self_nonneg _))
  exact (sub_eq_zero.1 (norm_eq_zero.1 h2)).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Remark 10.2**: a nonempty closed affine subspace of a Hilbert space has exactly one element of
minimal norm. -/
theorem existsUnique_norm_le (S : AffineSubspace ℂ H) (hne : (S : Set H).Nonempty)
    (hS : IsClosed (S : Set H)) : ∃! a, a ∈ S ∧ ∀ b ∈ S, ‖a‖ ≤ ‖b‖ := by
  let _ := InnerProductSpace.complexToReal (G := H)
  refine existsUnique_norm_le_of_convex hne hS.isComplete fun a ha b hb s t _ _ hst => ?_
  have h1 : s • a + t • b = AffineMap.lineMap a b ((t : ℂ)) := by
    rw [AffineMap.lineMap_apply_module]
    have h2 : (1 - (t : ℂ)) = ((s : ℝ) : ℂ) :=
      sub_eq_iff_eq_add.2 (by rw [← Complex.ofReal_add, hst, Complex.ofReal_one])
    rw [h2, Complex.coe_smul, Complex.coe_smul]
  rw [h1]
  exact AffineMap.lineMap_mem _ ha hb

/-- **Remark 10.2** for the completions of Section 7. Let `G` act linearly on a Hilbert space, let
`𝔐` be a subspace, and suppose that the completions of `F` in `𝔐` form a nonempty closed set. Then
exactly one completion has minimal norm. That the completions form an affine subspace, a translate
of `𝔐^G`, is Theorem 7.6. -/
theorem existsUnique_minimal_completion {G : Type*} [Group G] [DistribMulAction Gᵐᵒᵖ H]
    [SMulCommClass Gᵐᵒᵖ ℂ H] {N : Submodule ℂ H} {F : H} (hne : (Comp G N F).Nonempty)
    (hcl : IsClosed (Comp G N F)) :
    ∃! A, A ∈ Comp G N F ∧ ∀ B ∈ Comp G N F, ‖A‖ ≤ ‖B‖ := by
  let _ := InnerProductSpace.complexToReal (G := H)
  refine existsUnique_norm_le_of_convex hne hcl.isComplete fun a ha b hb s t _ _ hst => ?_
  refine ⟨add_mem ?_ ?_, fun g => ?_⟩
  · rw [← Complex.coe_smul]; exact N.smul_mem _ ha.1
  · rw [← Complex.coe_smul]; exact N.smul_mem _ hb.1
  · rw [← Complex.coe_smul, ← Complex.coe_smul, defect_add]
    rw [defect_smul, defect_smul, ha.2 g, hb.2 g, smul_neg, smul_neg, ← neg_add, ← add_smul,
      ← Complex.ofReal_add, hst, Complex.ofReal_one, one_smul]

omit [CompleteSpace H] in
/-- **Remark 10.2**, the minimal completion: a completion `A` has minimal norm if and only if it is
orthogonal to the space `𝔐^G` of invariant elements. This is the space that acts on the completions
in Theorem 7.6. -/
theorem minimal_completion_iff {G : Type*} [Group G] [DistribMulAction Gᵐᵒᵖ H]
    [SMulCommClass Gᵐᵒᵖ ℂ H] {N : Submodule ℂ H} {F A : H} (hA : A ∈ Comp G N F) :
    (∀ B ∈ Comp G N F, ‖A‖ ≤ ‖B‖) ↔ ∀ B ∈ invariants G N, inner ℂ A B = 0 := by
  have h1 := Submodule.norm_eq_iInf_iff_inner_eq_zero (invariants G N) (u := A) (zero_mem _)
  simp only [sub_zero] at h1
  rw [← h1]
  have hbdd : BddBelow (Set.range fun w : invariants G N => ‖A - w‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  constructor
  · intro h
    refine le_antisymm (le_ciInf fun w => h _ ?_) ((ciInf_le hbdd 0).trans_eq (by simp))
    have h2 := (Comp_torsor (G := G) (N := N) (F := F)).1 A hA (-(w : H)) (neg_mem w.2)
    rwa [← sub_eq_add_neg] at h2
  · intro h B hB
    obtain ⟨C, ⟨hC, hBC⟩, -⟩ := (Comp_torsor (G := G) (N := N) (F := F)).2 B hB A hA
    rw [h]
    refine (ciInf_le hbdd ⟨C, hC⟩).trans_eq ?_
    change ‖A - C‖ = ‖B‖
    rw [hBC, add_sub_cancel_right]

end CompletionMachine
