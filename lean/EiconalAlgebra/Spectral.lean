/-
"Eiconal Algebras in Dimension Twenty-Six", the numbers at `n = 26`: Theorem 10.5, Corollary 10.6
and Remark 10.2, in terms of the metric trace vector `ρ`.

The two cases are `ρ = 0` and `ρ ≠ 0`. `Dichotomy.lean` shows that they are the Albert branch and
the spin branch.
-/
import EiconalAlgebra.Projection

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)

/-- The orthogonal complement of `ker D_c = Der(J)` in `so(V, B)`. -/
noncomputable def derPerp (E : EiconalAlgebra k V) : Submodule k E.so :=
  E.pair.orthogonal E.kerSo

include hB in
/-- `dim so(V, B) = 325` for `n = 26`. -/
lemma finrank_so_26 (hn : finrank k V = 26) : finrank k E.so = 325 := by
  have h := finrank_so hB
  rw [hn] at h
  have h1 : (finrank k E.so : k) = ((325 : ℕ) : k) := by rw [h]; norm_num
  exact Nat.cast_injective h1

include hB in
/-- `Der(J)` and its orthogonal complement have dimensions adding up to `dim so(V, B)`. -/
lemma finrank_derPerp (h2 : 2 ≤ finrank k V) :
    finrank k E.kerSo + finrank k (derPerp E) = finrank k E.so := by
  have hP := projDer_spec hB h2
  have h1 := hP.finrank
  have h3 := (hP.compl hB).finrank
  rw [map_sub, LinearMap.trace_one, ← h1] at h3
  have h4 : ((finrank k E.kerSo + finrank k (derPerp E) : ℕ) : k) = (finrank k E.so : k) := by
    push_cast; rw [derPerp, h3]; ring
  exact Nat.cast_injective h4

include hB in
/-- `Der(J)` has the dimension of `ker D_c` inside `so(V, B)`. -/
lemma finrank_kerSo_eq_Der (h2 : 2 ≤ finrank k V) :
    finrank k E.kerSo = finrank k (Der k E.J) := by
  rw [finrank_kerSo, finrank_Der hB h2]

/-- Theorem 10.5 (Spectral constants), the case `ρ = 0`, `n = 26`: `‖c‖² = 182/3`,
`Tr R_* = 78`, `Tr(D_c* D_c) = 4914`, `R_* = (3/2) Π₅₂`, `D_c* D_c = 18 Π₂₇₃` and
`I = (1/18) D_c* D_c + (2/3) R_*`. Here `Π₅₂` is the orthogonal projection onto `Der(J)`, of
dimension 52, and `Π₂₇₃` that onto the orthogonal complement, of dimension 273. -/
theorem spectral_rho_zero (hn : finrank k V = 26) (h0 : E.rho hB = 0) :
    E.normSq hB = 182 / 3 ∧ trace k E.so (Rstar hB) = 78 ∧
      trace k E.so (DstarD hB) = 4914 ∧
      (∃ P P' : Module.End k E.so, IsOrthProj E.toMetricAlgebra P E.kerSo ∧
        IsOrthProj E.toMetricAlgebra P' (derPerp E) ∧ finrank k E.kerSo = 52 ∧
        finrank k (derPerp E) = 273 ∧ Rstar hB = (3 / 2 : k) • P ∧ DstarD hB = (18 : k) • P') ∧
      (1 : Module.End k E.so) = (1 / 18 : k) • DstarD hB + (2 / 3 : k) • Rstar hB := by
  obtain ⟨hP, hR⟩ := projDer_rho_zero hB h0
  have hD := DstarD_eq hB (by omega)
  have hd := finrank_Der_rho_zero hB h0 (by omega)
  have hs := finrank_derPerp hB (by omega)
  rw [finrank_so_26 hB hn, finrank_kerSo_eq_Der hB (by omega)] at hs
  rw [hn] at hd hR hD
  push_cast at hR hD
  refine ⟨?_, ?_, ?_, ⟨projDer E, 1 - projDer E, hP, hP.compl hB, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [(gram_form hB).2.2, h0, hn]; norm_num
  · rw [(trace_Rstar hB).2, h0, hn]; norm_num
  · rw [(trace_DstarD hB).2, h0, hn]; norm_num
  · rw [finrank_kerSo_eq_Der hB (by omega)]; omega
  · omega
  · rw [hR]; congr 1; norm_num
  · rw [hD]; congr 1; norm_num
  · rw [hR, hD]; module

/-- Theorem 10.5 (Spectral constants), the case `ρ ≠ 0`, `n = 26`: `B(ρ,ρ) = 96`,
`‖c‖² = 38/3`, `Tr R_* = 150`, `Tr(D_c* D_c) = 450`, `R_* = ½ Π₃₀₀`, `D_c* D_c = 18 Π₂₅` and
`I = (1/18) D_c* D_c + 2 R_*`. -/
theorem spectral_rho_ne (hn : finrank k V = 26) (hr : E.rho hB ≠ 0) :
    E.B (E.rho hB) (E.rho hB) = 96 ∧ E.normSq hB = 38 / 3 ∧ trace k E.so (Rstar hB) = 150 ∧
      trace k E.so (DstarD hB) = 450 ∧
      (∃ P P' : Module.End k E.so, IsOrthProj E.toMetricAlgebra P E.kerSo ∧
        IsOrthProj E.toMetricAlgebra P' (derPerp E) ∧ finrank k E.kerSo = 300 ∧
        finrank k (derPerp E) = 25 ∧ Rstar hB = (1 / 2 : k) • P ∧ DstarD hB = (18 : k) • P') ∧
      (1 : Module.End k E.so) = (1 / 18 : k) • DstarD hB + (2 : k) • Rstar hB := by
  obtain ⟨hP, hR⟩ := projDer_rho_ne hB (by omega) hr
  have hD := DstarD_eq hB (by omega)
  have hd := finrank_Der_rho_ne hB (by omega) hr
  have hs := finrank_derPerp hB (by omega)
  have hrr : E.B (E.rho hB) (E.rho hB) = 96 := by
    rw [form_rho_rho hB (by omega) hr, hn]; norm_num
  rw [finrank_so_26 hB hn, finrank_kerSo_eq_Der hB (by omega)] at hs
  rw [hn] at hd hD
  push_cast at hD
  refine ⟨hrr, ?_, ?_, ?_, ⟨projDer E, 1 - projDer E, hP, hP.compl hB, ?_, ?_, hR, ?_⟩, ?_⟩
  · rw [(gram_form hB).2.2, hrr, hn]; norm_num
  · rw [(trace_Rstar hB).2, hrr, hn]; norm_num
  · rw [(trace_DstarD hB).2, hrr, hn]; norm_num
  · rw [finrank_kerSo_eq_Der hB (by omega)]; omega
  · omega
  · rw [hD]; congr 1; norm_num
  · rw [hR, hD]; module

/-- Corollary 10.6 (A universal defect coefficient): for every nondegenerate eiconal algebra of
dimension 26, `D_c* D_c = 18 (I - Π_{Der J})`, equivalently `Π_{Der J} = I - (1/18) D_c* D_c`. -/
theorem universal_defect (hn : finrank k V = 26) :
    IsOrthProj E.toMetricAlgebra (projDer E) E.kerSo ∧
      DstarD hB = (18 : k) • (1 - projDer E) ∧
      projDer E = 1 - (1 / 18 : k) • DstarD hB := by
  have hD : DstarD hB = (18 : k) • (1 - projDer E) := by
    rw [DstarD_eq hB (by omega), hn]; congr 1; norm_num
  exact ⟨projDer_spec hB (by omega), hD, by rw [hD]; module⟩

/-- Remark 10.2 (Normalizing the defect): for `D̂_c = ⅓ D_c` and `ρ = 0`, `n = 26`,
`D̂_c* D̂_c = (1/9) D_c* D_c = 2 Π₂₇₃` and `I = ½ D̂_c* D̂_c + (2/3) R_*`. -/
theorem normalized_defect (hn : finrank k V = 26) (h0 : E.rho hB = 0) :
    (∀ A A' : E.so, triPair hB ((3⁻¹ : k) • E.DcSo A) ((3⁻¹ : k) • E.DcSo A') =
      E.pair (((1 / 9 : k) • DstarD hB) A) A') ∧
    (1 / 9 : k) • DstarD hB = (2 : k) • (1 - projDer E) ∧
    (1 : Module.End k E.so) = (1 / 2 : k) • ((1 / 9 : k) • DstarD hB) +
      (2 / 3 : k) • Rstar hB := by
  refine ⟨fun A A' => ?_, ?_, ?_⟩
  · rw [LinearMap.smul_apply]
    simp only [map_smul, LinearMap.smul_apply, pair_DstarD, smul_eq_mul]
    ring
  · rw [(universal_defect hB hn).2.1]; module
  · conv_lhs => rw [(spectral_rho_zero hB hn h0).2.2.2.2]
    module

end EiconalAlgebra
