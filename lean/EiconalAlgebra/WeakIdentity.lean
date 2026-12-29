/-
"Eiconal Algebras in Dimension Twenty-Six", the example after Proposition 10.4: the defect identity
(D) is weaker than axiom (E).

On the space of symmetric `4×4` matrices with trace zero, `n = 9`, take `B(x,y) = Tr(xy)` and
`x ⋆ y = t (½(xy + yx) - ¼ Tr(xy) I)`. Then `ρ = 0` and `M = t² I`. So (D) holds exactly for
`t² = 11/12`, and no `t` gives (E), since `x ⋆ x = 0` for `x = diag(1, 1, -1, -1)`. The operator `M`
is computed in an orthogonal basis.
-/
import EiconalAlgebra.Projectors
import EiconalAlgebra.SymMatrices

namespace EiconalAlgebra

open Module (Basis finrank)
open MetricAlgebra

variable {k : Type*} [Field k] [CharZero k]

namespace SymZero

lemma mul_bas (t : k) (i : Fin 9) (v : Fin 9 → k) :
    (alg t).mul (bas i) (coord.symm v) = t • coord.symm (pv (Pi.single i 1) v) := by
  rw [bas, Basis.coe_ofEquivFun, mul_coord]

lemma sum_pv (v : Fin 9 → k) :
    ∑ i, (q i : k)⁻¹ • pv (Pi.single i 1) (pv (Pi.single i 1) v) = v := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_succ, pv, q, Pi.single_apply] <;> ring

lemma sum_pv_self : ∑ i, (q i : k)⁻¹ • pv (Pi.single i (1 : k)) (Pi.single i 1) = 0 := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_succ, pv, q, Pi.single_apply] <;> ring

/-- `M = t² I`. -/
theorem Mop_alg (t : k) : (alg t).Mop (nondegenerate t) = (t ^ 2) • (1 : Module.End k _) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := coord.symm.surjective x
  have h1 : ∀ i, (alg t).mul (bas i) ((alg t).mul ((alg t).B.dualBasis (nondegenerate t) bas i)
      (coord.symm v)) =
      t ^ 2 • coord.symm ((q i : k)⁻¹ • pv (Pi.single i 1) (pv (Pi.single i 1) v)) := by
    intro i
    rw [dual, map_smul, LinearMap.smul_apply, mul_bas, map_smul, map_smul, mul_bas, map_smul]
    module
  rw [Mop_apply _ bas, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.smul_sum, ← map_sum, sum_pv]
  rfl

/-- `ρ = 0`. -/
theorem rho_alg (t : k) : (alg t).rho (nondegenerate t) = 0 := by
  have h1 : ∀ i, (alg t).mul (bas i) ((alg t).B.dualBasis (nondegenerate t) bas i) =
      t • coord.symm ((q i : k)⁻¹ • pv (Pi.single i 1) (Pi.single i 1)) := by
    intro i
    have h2 : bas (k := k) i = coord.symm (Pi.single i 1) := by
      rw [bas, Basis.coe_ofEquivFun]
    rw [dual, map_smul, map_smul]
    conv_lhs => rw [h2, mul_coord]
    module
  rw [rho_eq_sum _ bas, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.smul_sum, ← map_sum,
    sum_pv_self, map_zero, smul_zero]

end SymZero

open SymZero

/-- The example after Proposition 10.4: for the product `x ⋆ y = t (½(xy + yx) - ¼ Tr(xy) I)` on
the symmetric `4×4` matrices with trace zero, where `B(x,y) = Tr(xy)` and `n = 9`, one has `ρ = 0`
and `M = t² I`. The defect identity (D) holds if and only if `t² = 11/12`, and axiom (E) holds for
no `t`. So (D) does not imply (E). -/
theorem SymZero.defect_identity_weaker (t : k) :
    finrank k (SymZero k) = 9 ∧ (alg t).rho (nondegenerate t) = 0 ∧
      (alg t).Mop (nondegenerate t) = (t ^ 2) • (1 : Module.End k _) ∧
      (DstarD (nondegenerate t) = (((finrank k (SymZero k) : k) + 10) / 2) •
          (1 : Module.End k (alg t).so) - (12 : k) • Rstar (nondegenerate t) -
          (3 / 2 : k) • antiComm ((alg t).L ((alg t).rho (nondegenerate t)))
            ((alg t).mul_adj ((alg t).rho (nondegenerate t))) ↔ t ^ 2 = 11 / 12) ∧
      ¬ ∀ x, (alg t).mul x ((alg t).mul x x) = (6⁻¹ * (alg t).B x x) • x := by
  refine ⟨finrank_eq, rho_alg t, Mop_alg t, ?_, fun h => ?_⟩
  · rw [defect_identity_iff_contraction _ (by rw [finrank_eq]; norm_num), Mop_alg, rho_alg,
      finrank_eq, show (alg t).L 0 = 0 from map_zero (alg t).mul, zero_add, smul_smul]
    constructor
    · intro h
      have h1 := congrArg (fun T : Module.End k (SymZero k) => (alg t).B (T (bas 0)) (bas 0)) h
      have h2 : (alg t).B (bas 0) (bas 0) = 4 := by
        rw [bas, Basis.coe_ofEquivFun, form_coord]
        simp [q, Pi.single_apply]
      simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, h2, smul_eq_mul] at h1
      push_cast at h1
      linear_combination (1 / 8 : k) * h1
    · intro h
      rw [h]
      congr 1
      push_cast
      ring
  · have h0 : pv (Pi.single 0 (1 : k)) (Pi.single 0 1) = 0 := by
      ext j
      fin_cases j <;> simp [pv]
    have h1 := congrArg ((alg t).B (coord.symm (Pi.single 0 1)))
      (h (coord.symm (Pi.single 0 1)))
    rw [mul_coord, h0, map_zero, smul_zero, map_zero, map_zero, map_smul, form_coord] at h1
    simp [q, Pi.single_apply] at h1

end EiconalAlgebra
