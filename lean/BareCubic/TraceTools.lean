/-
Section 13 of "Eiconal Algebras in Dimension Twenty-Six": linear algebra for the traces in the proof
of Theorem 13.1.

* The trace is additive in exact sequences.
* If an operator `T` on a space of dimension `m` is diagonalizable with rational eigenvalues, then
  `(Tr T)² ≤ m Tr T²`, with equality only if `T` is a scalar.
* `Tr(σ (f ⊗ g)) = Tr(f g)` for the exchange `σ` of the factors of `W ⊗ W`, and the trace of
  `Y ↦ A Y B` on `End W` is `Tr A Tr B`.
-/
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Trace

namespace BareCubic

open Module TensorProduct

variable {k : Type*} [Field k]

section Exact

variable {M N P : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
  [AddCommGroup N] [Module k N] [FiniteDimensional k N] [AddCommGroup P] [Module k P]
  [FiniteDimensional k P]

/-- The trace is additive: if `0 → N → M → P → 0` is exact and the operators `g`, `f`, `h` are
compatible with the maps, then `Tr f = Tr g + Tr h`. -/
theorem trace_exact {i : N →ₗ[k] M} {p : M →ₗ[k] P} (hi : Function.Injective i)
    (hp : Function.Surjective p) (hip : LinearMap.range i = LinearMap.ker p) {f : Module.End k M}
    {g : Module.End k N} {h : Module.End k P} (hg : ∀ x, f (i x) = i (g x))
    (hh : ∀ x, p (f x) = h (p x)) :
    LinearMap.trace k M f = LinearMap.trace k N g + LinearMap.trace k P h := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have hs' : ∀ y, p (s y) = y := fun y => LinearMap.congr_fun hs y
  have hr' : ∀ y, r (i y) = y := fun y => LinearMap.congr_fun hr y
  -- a retraction `r'` with `i r' + s p = 1`
  set r' : M →ₗ[k] N := r ∘ₗ (LinearMap.id - s ∘ₗ p) with hr'def
  have h1 : ∀ m, i (r' m) + s (p m) = m := fun m => by
    have h2 : m - s (p m) ∈ LinearMap.range i := by
      rw [hip, LinearMap.mem_ker, map_sub, hs', sub_self]
    obtain ⟨y, hy⟩ := h2
    have h3 : r' m = y := by
      simp only [hr'def, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [← hy, hr']
    rw [h3, hy, sub_add_cancel]
  have hpi : ∀ y, p (i y) = 0 := fun y => by
    have : i y ∈ LinearMap.ker p := hip ▸ LinearMap.mem_range_self i y
    exact this
  have h2 : f = i ∘ₗ (r' ∘ₗ f) + s ∘ₗ (p ∘ₗ f) := LinearMap.ext fun m => (h1 (f m)).symm
  have h3 : (r' ∘ₗ f) ∘ₗ i = g := LinearMap.ext fun y => by
    simp only [LinearMap.comp_apply, hr'def, LinearMap.sub_apply, LinearMap.id_apply, hg, hpi,
      map_zero, sub_zero, hr']
  have h4 : (p ∘ₗ f) ∘ₗ s = h := LinearMap.ext fun y => by
    simp only [LinearMap.comp_apply, hh, hs']
  conv_lhs => rw [h2]
  rw [map_add, LinearMap.trace_comp_comm' (r' ∘ₗ f) i, LinearMap.trace_comp_comm' (p ∘ₗ f) s, h3,
    h4]

omit [FiniteDimensional k M] [FiniteDimensional k N] [FiniteDimensional k P] in
/-- Compatible operators have compatible powers. -/
lemma pow_compat {i : N →ₗ[k] M} {f : Module.End k M} {g : Module.End k N}
    (hg : ∀ x, f (i x) = i (g x)) (m : ℕ) (x : N) : (f ^ m) (i x) = i ((g ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hg]

end Exact

/-! ### Operators with rational eigenvalues -/

section Rational

variable [CharZero k] {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]

/-- An operator whose eigenspaces for rational eigenvalues span the space has a basis of
eigenvectors. -/
lemma exists_eigenbasis {T : Module.End k M} (hT : ⨆ q : ℚ, T.eigenspace (q : k) = ⊤) :
    ∃ (m : ℕ) (v : Basis (Fin m) k M) (μ : Fin m → ℚ), ∀ i, T (v i) = (μ i : k) • v i := by
  classical
  have h1 : iSupIndep fun q : ℚ => T.eigenspace (q : k) :=
    T.eigenspaces_iSupIndep.comp Rat.cast_injective
  have h2 := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h1 hT
  let v := h2.collectedBasis fun q => finBasis k (T.eigenspace (q : k))
  have : Fintype ((q : ℚ) × Fin (finrank k (T.eigenspace (q : k)))) :=
    FiniteDimensional.fintypeBasisIndex v
  let e := Fintype.equivFin ((q : ℚ) × Fin (finrank k (T.eigenspace (q : k))))
  refine ⟨_, v.reindex e, fun i => (e.symm i).1, fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Module.End.mem_eigenspace_iff.1 (h2.collectedBasis_mem _ (e.symm i))

omit [CharZero k] [FiniteDimensional k M] in
/-- The trace of an operator with a basis of eigenvectors. -/
lemma trace_of_eigenbasis {m : ℕ} (v : Basis (Fin m) k M) {T : Module.End k M} {μ : Fin m → k}
    (h : ∀ i, T (v i) = μ i • v i) : LinearMap.trace k M T = ∑ i, μ i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k v, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => by simp [LinearMap.toMatrix_apply, h]

/-- The inequality of Cauchy and Schwarz for the traces of an operator that is diagonalizable with
rational eigenvalues: `(Tr T)² ≤ m Tr T²` with `m = dim M`, and if equality holds, then
`T = (Tr T / m)`. -/
theorem trace_sq_le {T : Module.End k M} (hT : ⨆ q : ℚ, T.eigenspace (q : k) = ⊤) :
    ∃ a₁ a₂ : ℚ, LinearMap.trace k M T = a₁ ∧ LinearMap.trace k M (T ^ 2) = a₂ ∧
      a₁ ^ 2 ≤ finrank k M * a₂ ∧
      (a₁ ^ 2 = finrank k M * a₂ → ∀ x, (finrank k M : k) • T x = (a₁ : k) • x) := by
  obtain ⟨m, v, μ, hv⟩ := exists_eigenbasis hT
  have hm : finrank k M = m := by rw [finrank_eq_card_basis v, Fintype.card_fin]
  have hv2 : ∀ i, (T ^ 2) (v i) = ((μ i : k) ^ 2) • v i := fun i => by
    rw [pow_two, Module.End.mul_apply, hv, map_smul, hv, smul_smul, pow_two]
  have key : ∑ i, ((m : ℚ) * μ i - ∑ j, μ j) ^ 2 =
      m * (m * ∑ i, μ i ^ 2 - (∑ j, μ j) ^ 2) := by
    have h1 : ∀ i, ((m : ℚ) * μ i - ∑ j, μ j) ^ 2 =
        m ^ 2 * μ i ^ 2 - (2 * m * ∑ j, μ j) * μ i + (∑ j, μ j) ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  refine ⟨∑ i, μ i, ∑ i, μ i ^ 2, ?_, ?_, ?_, fun h0 => ?_⟩
  · rw [trace_of_eigenbasis v hv]
    push_cast
    rfl
  · rw [trace_of_eigenbasis v hv2]
    rw [Rat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_two, pow_two, Rat.cast_mul]
  · rw [hm]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp
    · have h1 : 0 ≤ (m : ℚ) * (m * ∑ i, μ i ^ 2 - (∑ j, μ j) ^ 2) := by
        rw [← key]
        exact Finset.sum_nonneg fun i _ => sq_nonneg _
      have h2 : (0 : ℚ) < m := by exact_mod_cast h0
      have h3 := (mul_nonneg_iff_of_pos_left h2).1 h1
      linarith
  · rw [hm] at h0 ⊢
    rw [h0, sub_self, mul_zero] at key
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 key
    have h2 : (m : k) • T = ((∑ i, μ i : ℚ) : k) • LinearMap.id := v.ext fun i => by
      have h3 : (m : ℚ) * μ i = ∑ j, μ j :=
        sub_eq_zero.1 (eq_zero_of_pow_eq_zero (h1 i (Finset.mem_univ i)))
      rw [LinearMap.smul_apply, hv, smul_smul, LinearMap.smul_apply, LinearMap.id_apply, ← h3]
      push_cast
      rfl
    exact fun x => LinearMap.congr_fun h2 x

end Rational

/-! ### Traces on `W ⊗ W` and on `End W` -/

section Tensor

variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- The trace of `(f ⊗ g)` composed with the exchange of the factors of `W ⊗ W`. -/
theorem trace_map_comm (f g : Module.End k W) :
    LinearMap.trace k (W ⊗[k] W) (TensorProduct.map f g ∘ₗ (TensorProduct.comm k W W).toLinearMap) =
      LinearMap.trace k W (f * g) := by
  classical
  let v := finBasis k W
  rw [LinearMap.trace_eq_matrix_trace k (v.tensorProduct v), LinearMap.trace_eq_matrix_trace k v,
    Matrix.trace, Fintype.sum_prod_type, Matrix.trace, LinearMap.toMatrix_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, Basis.tensorProduct_apply, LinearMap.comp_apply]
  change (v.tensorProduct v).repr (TensorProduct.map f g (TensorProduct.comm k W W (v i ⊗ₜ v j)))
    (i, j) = _
  rw [TensorProduct.comm_tmul, TensorProduct.map_tmul, Basis.tensorProduct_repr_tmul_apply,
    smul_eq_mul, mul_comm]

/-- The trace of `Y ↦ A Y B` on `End W` is `Tr A Tr B`. -/
theorem trace_mulLeft_mulRight (A B : Module.End k W) :
    LinearMap.trace k (Module.End k W) (LinearMap.mulLeft k A * LinearMap.mulRight k B) =
      LinearMap.trace k W A * LinearMap.trace k W B := by
  classical
  have h1 : LinearMap.mulLeft k A * LinearMap.mulRight k B =
      (dualTensorHomEquiv k W W).conj (TensorProduct.map (Module.Dual.transpose B) A) := by
    rw [LinearEquiv.conj_apply, LinearEquiv.eq_comp_toLinearMap_symm]
    refine TensorProduct.ext' fun f w => LinearMap.ext fun x => ?_
    simp [Module.Dual.transpose_apply]
  rw [h1, LinearMap.trace_conj', LinearMap.trace_tensorProduct', LinearMap.trace_transpose',
    mul_comm]

end Tensor

end BareCubic
