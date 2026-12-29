/-
The operators of the tables in `RootTables.lean` as operators on `k²⁷`, for Theorem 13.1 (i) of
"Eiconal Algebras in Dimension Twenty-Six". The generators `h_i, e_i, f_i` annihilate the cubic form
of `SplitCubic.lean`, and the 78 operators are linearly independent.
-/
import BareCubic.RootTables
import BareCubic.SplitCubic

namespace BareCubic

open Module F4Rigidity

attribute [local instance 100] LieRing.ofAssociativeRing

section LieAlg

variable (k : Type*) [Field k] [CharZero k]

omit [CharZero k] in
/-- The operators given by the table are linearly independent. -/
lemma linearIndependent_tab : LinearIndependent k fun n => op k (tab n) := by
  have key : ∀ (d : Sparse), ∃ φ : Module.End k (Fin 27 → k) →ₗ[k] k,
      ∀ l, φ (op k l) = (pairS d l : k) := by
    intro d
    induction d with
    | nil => exact ⟨0, fun l => by simp [pairS]⟩
    | cons p d h =>
      obtain ⟨φ, hφ⟩ := h
      refine ⟨(p.2.2 : k) • (LinearMap.proj p.2.1 ∘ₗ LinearMap.applyₗ (Pi.single p.1 1)) + φ,
        fun l => ?_⟩
      rw [LinearMap.add_apply, hφ, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.applyₗ_apply_apply, LinearMap.proj_apply, op_single, smul_eq_mul, pairS, pairS,
        List.map_cons, List.sum_cons]
      push_cast
      rfl
  rw [Fintype.linearIndependent_iff]
  intro g hg m
  obtain ⟨φ, hφ⟩ := key (tabDual m)
  have h1 := congrArg φ hg
  rw [map_sum, map_zero, Finset.sum_congr rfl fun n _ => by
    rw [map_smul, hφ, dual_tab, smul_eq_mul]] at h1
  simpa using h1

variable {k}

/-- The infinitesimal invariance of the cubic form under the operator of a list. -/
lemma op_mem {l : Sparse} (h : ∀ x : Fin 27 → k, cubicForm k x x (op k l x) = 0) :
    op k l ∈ splitE6 k :=
  (mem_cubicStab_iff (cubicForm_swap k) (cubicForm_swap' k) _).2 h

lemma tabE_mem (i : Fin 6) : op k (tabE i) ∈ splitE6 k := by
  refine op_mem fun x => ?_
  rw [cubicForm_apply_self]
  fin_cases i <;> simp [cubicTable, op_apply, tabE] <;> ring

lemma tabF_mem (i : Fin 6) : op k (tabF i) ∈ splitE6 k := by
  refine op_mem fun x => ?_
  rw [cubicForm_apply_self]
  fin_cases i <;> simp [cubicTable, op_apply, tabF] <;> ring

omit [CharZero k] in
lemma op_nil : op k ([] : Sparse) = 0 :=
  LinearMap.ext fun x => funext fun i => by simp [op_apply]

omit [CharZero k] in
lemma lie_E_F (i : Fin 6) : ⁅op k (tabE i), op k (tabF i)⁆ = op k (tabH i) := by
  rw [lie_op (rel_ef i), one_smul]

lemma tabH_mem (i : Fin 6) : op k (tabH i) ∈ splitE6 k := by
  rw [← lie_E_F]
  exact (splitE6 k).lie_mem (tabE_mem i) (tabF_mem i)

end LieAlg

end BareCubic
