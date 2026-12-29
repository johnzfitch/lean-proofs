/-
"Eiconal Algebras in Dimension Twenty-Six", an addition to Proposition 10.14 (Converse to the defect
identity) for dimension 2, which is not in the paper. For `n ≥ 3` the defect identity (D) and
`D_c R_* = 0` give (E), see `EiconalAlgebra.Converse`. For `n = 2` they do not in general
(`defect_converse_fails_two`). This file says when they do. They give `B(ρ,ρ) = 0`, and then (E)
holds if and only if `ρ = 0`. So for `n = 2` the converse holds if `B(x,x) = 0` only for `x = 0`,
for instance if `k = ℝ` and `B` is definite.

Proof. `so(V,B)` is a line, so `D_c R_* = 0` says `R_* = 0` or `D_c = 0`. The second is impossible:
it gives `ρ = 0` and `D_c* D_c = 0`, against the trace of (D). The traces of (D) and of `R_*` are
now two linear equations for `‖c‖²` and `B(ρ,ρ)`, with the solution `‖c‖² = 2/3`, `B(ρ,ρ) = 0`. If
`ρ = 0`, every `L_x` has trace zero, so `L_x²` is a scalar, hence `M` is one, and this is (26).
-/
import EiconalAlgebra.Converse
import EiconalAlgebra.Dimensions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]

/-- An operator with trace zero on a plane has a scalar square. -/
private lemma sq_of_trace_zero (b : Basis (Fin 2) k V) {T : Module.End k V} (h : trace k V T = 0) :
    T * T = (2⁻¹ * trace k V (T * T)) • (1 : Module.End k V) := by
  classical
  refine (LinearMap.toMatrix b b).injective ?_
  rw [LinearMap.trace_eq_matrix_trace k b] at h ⊢
  rw [map_smul, LinearMap.toMatrix_mul, LinearMap.toMatrix_one]
  generalize LinearMap.toMatrix b b T = P at *
  rw [Matrix.trace_fin_two] at h ⊢
  have h2 := two_ne_zero (α := k)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_one,
      mul_zero] <;>
    field_simp
  · linear_combination (P 0 0 - P 1 1) * h
  · linear_combination P 0 1 * h
  · linear_combination P 1 0 * h
  · linear_combination (P 1 1 - P 0 0) * h

variable [FiniteDimensional k V] {A : MetricAlgebra k V} (hB : A.B.Nondegenerate)

/-- For `dim V = 2` and `ρ = 0` the operator `2M` is the scalar `‖c‖²`. -/
private lemma two_Mop (hn : finrank k V = 2) (h0 : A.rho hB = 0) :
    (2 : k) • A.Mop hB = A.normSq hB • (1 : Module.End k V) := by
  let b : Basis (Fin 2) k V := Module.finBasisOfFinrankEq k V hn
  let b' := A.B.dualBasis hB b
  have ht : ∀ x, trace k V (A.L x) = 0 := (rho_eq_zero_iff hB).1 h0
  have h1 : ∀ x y, A.L x * A.L y + A.L y * A.L x =
      trace k V (A.L x * A.L y) • (1 : Module.End k V) := by
    intro x y
    have e1 := sq_of_trace_zero b (ht (x + y))
    have e2 := sq_of_trace_zero b (ht x)
    have e3 := sq_of_trace_zero b (ht y)
    have e4 : A.L (x + y) = A.L x + A.L y := map_add A.mul x y
    rw [e4] at e1
    simp only [mul_add, add_mul, map_add, LinearMap.trace_mul_comm k (A.L y) (A.L x)] at e1
    linear_combination (norm := skip) e1 - e2 - e3
    match_scalars <;> field_simp <;> ring
  have h2 : A.Mop hB = ∑ i, A.L (b' i) * A.L (b i) := (Mop_eq_sum hB b).trans
    (sum_swap hB b ((LinearMap.mul k (Module.End k V)).compl₁₂ A.mul A.mul))
  calc (2 : k) • A.Mop hB = ∑ i, A.L (b i) * A.L (b' i) + ∑ i, A.L (b' i) * A.L (b i) := by
        rw [← h2, ← Mop_eq_sum hB b, two_smul]
    _ = A.normSq hB • 1 := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h1 (b i) (b' i),
          ← Finset.sum_smul, ← map_sum, ← Mop_eq_sum hB b, normSq_eq_trace]

/-- Proposition 10.14 for `dim V = 2`. Let `⋆` be commutative with `B` associative and nondegenerate
over a field of characteristic zero, and suppose the defect identity (D) and `D_c R_* = 0`. Then
`B(ρ,ρ) = 0`, and (E) holds if and only if `ρ = 0`. In `defect_converse_fails_two` the vector `ρ` is
isotropic and not zero. -/
theorem MetricAlgebra.defect_converse_two (hn : finrank k V = 2)
    (hD : DstarD hB = (((finrank k V : k) + 10) / 2) • (1 : Module.End k A.so) -
      (12 : k) • Rstar hB - (3 / 2 : k) • antiComm (A.L (A.rho hB)) (A.mul_adj (A.rho hB)))
    (hR : A.DcSo ∘ₗ Rstar hB = 0) :
    A.B (A.rho hB) (A.rho hB) = 0 ∧
      ((∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x) ↔ A.rho hB = 0) := by
  have hn' : (finrank k V : k) = 2 := by rw [hn]; norm_num
  have hs : finrank k A.so = 1 := by
    have h := finrank_so (E := A) hB
    rw [hn'] at h
    have h' : (finrank k A.so : k) = (1 : ℕ) := h.trans (by norm_num)
    exact_mod_cast h'
  -- the trace of (D)
  have t1 := trace_DstarD_general hB
  have t2 := congrArg (trace k A.so) hD
  rw [t1, map_sub, map_sub, map_smul, map_smul, map_smul, LinearMap.trace_one, hs,
    trace_antiComm hB, trace_L_rho hB] at t2
  have t3 := trace_Rstar_general hB
  rw [← normSq_eq_trace hB] at t3
  rw [t3, hn'] at t2
  rw [hn'] at t3
  simp only [smul_eq_mul, Nat.cast_one] at t2
  -- `R_* = 0`
  have hR0 : Rstar hB = 0 := by
    obtain ⟨X, hX, hX1⟩ := finrank_eq_one_iff'.1 hs
    obtain ⟨a, ha⟩ := hX1 (Rstar hB X)
    by_cases h0 : a = 0
    · refine LinearMap.ext fun Y => ?_
      obtain ⟨t, rfl⟩ := hX1 Y
      rw [map_smul, ← ha, h0, zero_smul, smul_zero, LinearMap.zero_apply]
    · exfalso
      have h1 : A.DcSo X = 0 := by
        have h2 : A.DcSo (Rstar hB X) = 0 := LinearMap.congr_fun hR X
        rw [← ha, map_smul] at h2
        exact (smul_eq_zero.1 h2).resolve_left h0
      have h2 : A.DcSo = 0 := LinearMap.ext fun Y => by
        obtain ⟨t, rfl⟩ := hX1 Y
        rw [map_smul, h1, smul_zero, LinearMap.zero_apply]
      have h3 : A.rho hB = 0 := by
        by_contra hr
        obtain ⟨y, hy⟩ : ∃ y, A.B (A.rho hB) y ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hr (eq_zero hB hc)
        have h4 : ∀ x, A.B y (A.rho hB) • x = A.B x (A.rho hB) • y := fun x => by
          have h5 := kerDefect_rho A hB (A := A.wedge x y)
            ⟨A.wedge_mem x y, LinearMap.congr_fun h2 (A.wedgeSo x y)⟩
          rw [wedge_apply] at h5
          exact sub_eq_zero.1 h5
        have h5 : finrank k V ≤ 1 := finrank_le_one y fun x =>
          ⟨(A.B y (A.rho hB))⁻¹ * A.B x (A.rho hB), by
            rw [mul_smul, ← h4, smul_smul, inv_mul_cancel₀ (by rwa [A.symm]), one_smul]⟩
        omega
      have h4 : DstarD hB = 0 := by rw [DstarD, h2, LinearMap.comp_zero]
      rw [h4, h3, map_zero, map_zero, hn'] at t1
      rw [h3, map_zero] at t2
      have h5 : (2 : k) = 0 := by linear_combination -(1 / 3 : k) * t1 - t2
      exact two_ne_zero h5
  rw [hR0, map_zero] at t3
  have hr : A.B (A.rho hB) (A.rho hB) = 0 := by linear_combination (2 / 9 : k) * (t2 - 6 * t3)
  have hN : A.normSq hB = 2 / 3 := by linear_combination 2 * t3 + hr
  refine ⟨hr, fun h => ?_, fun h0 => ?_⟩
  · let E : EiconalAlgebra k V := { A with eiconal := h }
    exact rho_eq_zero_of_two (E := E) hB hn
  · refine eiconal_of_contraction hB ?_ fun x y => ⟨A.delta_mem x y, ?_⟩
    · rw [two_Mop hB hn h0, hN, h0, show A.L 0 = 0 from map_zero A.mul, zero_add, hn']
      norm_num
    · have h := LinearMap.congr_fun hR (A.wedgeSo x y)
      rw [LinearMap.comp_apply, Rstar_wedge] at h
      exact h

/-- Proposition 10.14 for `dim V = 2` and an anisotropic form `B`, for instance a definite form over
`ℝ`: the defect identity (D) and `D_c R_* = 0` hold together if and only if (E) holds. -/
theorem MetricAlgebra.defect_converse_anisotropic (hn : finrank k V = 2)
    (ha : ∀ x, A.B x x = 0 → x = 0) :
    (DstarD hB = (((finrank k V : k) + 10) / 2) • (1 : Module.End k A.so) -
        (12 : k) • Rstar hB - (3 / 2 : k) • antiComm (A.L (A.rho hB)) (A.mul_adj (A.rho hB)) ∧
      A.DcSo ∘ₗ Rstar hB = 0) ↔
    ∀ x, A.mul x (A.mul x x) = (6⁻¹ * A.B x x) • x := by
  constructor
  · rintro ⟨hD, hR⟩
    have h := defect_converse_two hB hn hD hR
    exact h.2.2 (ha _ h.1)
  · intro h
    let E : EiconalAlgebra k V := { A with eiconal := h }
    exact ⟨defect_identity (E := E) hB, LinearMap.ext fun X => (Dc_Rstar (E := E) hB X).2⟩

end EiconalAlgebra
