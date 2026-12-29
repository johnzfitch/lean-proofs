/-
"Eiconal Algebras in Dimension Twenty-Six", four statements outside the main line.

* Remark 2.1: `J_spin(W, q)` has degree 2, for `W ≠ 0`.
* Definition 2.1 asks that an Albert algebra is central, and says that it has dimension 27. This
  condition is needed. `H₃(𝕆)` over `ℂ`, taken as an algebra over `ℝ`, is simple and exceptional
  and has dimension 54.
* Remark 5.1: the spin branch passes the tests that the cubic norm, the dimension, the degree and
  the real trace form give. The isometry of the two trace forms is written down over every field of
  characteristic zero, for the sum of 25 squares and the octonions of the sum of eight squares.
* Remark 7.1: on `k ⊕ J_spin(25)` the trace of the multiplications is not proportional to the
  generic trace.
-/
import EiconalAlgebra.Coordinates
import EiconalAlgebra.Degree
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra
open TensorProduct

universe u v w

/-! ### Remark 2.1: the degree of a spin factor -/

section Degree

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

/-- The powers of `z` in `J_spin(W, q)` lie in the span of `1` and `z`. -/
lemma JSpin.pw_mem_span {Q : QuadraticForm k W} (z : JSpin Q) (n : ℕ) :
    pw z n ∈ Submodule.span k (Set.range ![1, z]) := by
  have m0 : (1 : JSpin Q) ∈ Submodule.span k (Set.range ![1, z]) :=
    Submodule.subset_span ⟨0, rfl⟩
  have m1 : z ∈ Submodule.span k (Set.range ![1, z]) := Submodule.subset_span ⟨1, rfl⟩
  have m2 : z * z ∈ Submodule.span k (Set.range ![1, z]) := by
    have h : z * z = (2 * z.re) • z - (z.re ^ 2 - qform Q z.im z.im) • 1 := by
      have := JSpin.quadratic z
      linear_combination (norm := module) this
    rw [h]
    exact sub_mem (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _ m0)
  induction n with
  | zero => exact m0
  | succ n ih =>
    change z * pw z n ∈ _
    refine Submodule.span_induction (p := fun w _ => z * w ∈ _) ?_ ?_ ?_ ?_ ih
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · simpa using m1
      · exact m2
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
    · intro a b _ hb; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb

/-- Remark 2.1: for `W ≠ 0` the Jordan algebra `J_spin(W, q)` has degree 2, for every quadratic form
`q`. For `W = 0` it is `k` and has degree 1. -/
theorem JSpin.genericDegree_eq_two [Nontrivial W] (Q : QuadraticForm k W) :
    genericDegree k (JSpin Q) = 2 := by
  have hs : ∀ z : JSpin Q,
      Submodule.span k (Set.range (pw z)) ≤ Submodule.span k (Set.range ![1, z]) := fun z => by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact JSpin.pw_mem_span z n
  have hf : ∀ z : JSpin Q, FiniteDimensional k (Submodule.span k (Set.range ![1, z])) :=
    fun z => FiniteDimensional.span_of_finite k (Set.finite_range _)
  have hle : ∀ z : JSpin Q, elementDegree k z ≤ 2 := fun z =>
    (Submodule.finrank_mono (hs z)).trans
      ((finrank_range_le_card (R := k) ![1, z]).trans_eq (Fintype.card_fin 2))
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let z : JSpin Q := ⟨0, w⟩
  have hz : LinearIndependent k ![1, z] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 : s * 1 + t * 0 = 0 := congrArg JSpin.re h
    have h2 : s • (0 : W) + t • w = 0 := congrArg JSpin.im h
    rw [smul_zero, zero_add] at h2
    exact ⟨by simpa using h1, (smul_eq_zero.1 h2).resolve_right hw⟩
  have hz2 : 2 ≤ elementDegree k z := by
    have h1 : Submodule.span k (Set.range ![1, z]) ≤ Submodule.span k (Set.range (pw z)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, by simp [pw]⟩
    have h2 : FiniteDimensional k (Submodule.span k (Set.range (pw z))) :=
      Submodule.finiteDimensional_of_le (hs z)
    have h3 := Submodule.finrank_mono h1
    rwa [finrank_span_eq_card hz, Fintype.card_fin] at h3
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨z, rfl⟩; exact hle z
  · exact hz2.trans (le_csSup ⟨2, by rintro _ ⟨z, rfl⟩; exact hle z⟩ ⟨z, rfl⟩)

end Degree

/-! ### Definition 2.1: the dimension 27 needs a central algebra -/

section Central

variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  [FiniteDimensional k V] {E : EiconalAlgebra k V}

/-- Let `J = ke ⊕ V` be an Albert algebra of dimension 27 over `k` and `K` a finite extension of
`k`. The algebra `K ⊗ J`, taken over `k`, is again a simple exceptional Jordan algebra, and its
dimension is `27 [K : k]`. -/
theorem isAlbert_restrictScalars (hB : E.B.Nondegenerate) (hn : finrank k V = 26)
    (ha : IsAlbert k E.J) (K : Type w) [Field K] [CharZero K] [Algebra k K]
    [Module k (E.baseChange K).J] [IsScalarTower k K (E.baseChange K).J] :
    IsAlbert k (E.baseChange K).J ∧ finrank k (E.baseChange K).J = finrank k K * 27 := by
  have h1 := isAlbert_baseChange hB hn ha K
  have hs : ∀ (a : k) (z : (E.baseChange K).J), a • z = algebraMap k K a • z :=
    fun a z => algebra_compatible_smul K a z
  refine ⟨⟨h1.simple, fun hs' => ha.exceptional ?_⟩, ?_⟩
  · refine hs'.of_injective
      { toFun := fun z => ⟨algebraMap k K z.re, 1 ⊗ₜ z.im⟩
        map_add' := fun z w => by
          ext
          · simp
          · simp [tmul_add]
        map_smul' := fun a z => by
          rw [RingHom.id_apply, hs]
          refine J.ext (map_mul _ _ _) ?_
          change (1 : K) ⊗ₜ[k] (a • z.im) = algebraMap k K a • ((1 : K) ⊗ₜ[k] z.im)
          rw [algebraMap_smul, tmul_smul] } ?_ ?_
    · intro z w h
      have e1 : algebraMap k K z.re = algebraMap k K w.re := congrArg J.re h
      have e2 : (1 : K) ⊗ₜ[k] z.im = 1 ⊗ₜ w.im := congrArg J.im h
      refine J.ext ((algebraMap k K).injective e1) ?_
      exact Module.Flat.tensorProduct_mk_injective k V K e2
    · intro z w
      refine J.ext ?_ ?_
      · change algebraMap k K (z.re * w.re + 3⁻¹ * E.B z.im w.im) = algebraMap k K z.re *
          algebraMap k K w.re + 3⁻¹ * (E.baseChange K).B (1 ⊗ₜ z.im) (1 ⊗ₜ w.im)
        simp only [baseChange_B_tmul, map_add, map_mul, map_inv₀, map_ofNat, mul_one]
      · change (1 : K) ⊗ₜ[k] (z * w).im = _
        simp [tmul_add]
  · rw [← Module.finrank_mul_finrank k K, J.finrank_eq, finrank_baseChange, hn]

/-- Definition 2.1 says that a central simple exceptional Jordan algebra over `k` has dimension 27.
For algebras that are not central this is false: `H₃(𝕆)` over `ℂ`, taken as an algebra over `ℝ`, is
simple and exceptional and has dimension 54. -/
theorem exists_albert_dim_54 :
    IsAlbert ℝ ((albertModel ℝ).baseChange ℂ).J ∧
      finrank ℝ ((albertModel ℝ).baseChange ℂ).J = 54 := by
  obtain ⟨h1, h2⟩ := isAlbert_restrictScalars (albertModel_nondegenerate ℝ)
    (finrank_albertModel ℝ) (albert_branch_occurs ℝ).2.2.1 ℂ
  exact ⟨h1, by rw [h2, Complex.finrank_real_complex]⟩

end Central

/-! ### Remark 5.1 -/

section Hostile

/-- The isometry between the trace-zero spaces of the two models of Example 5.1:
`(a, b, x₁, x₂, x₃) ↦ (b/2, (a + b/2, x₁, x₂, x₃))`. -/
def modelMap (k : Type u) [Field k] : (k × k × Oct k × Oct k × Oct k) →ₗ[k] k × (Fin 25 → k) where
  toFun x := (2⁻¹ * x.2.1, ![x.1 + 2⁻¹ * x.2.1,
    x.2.2.1.1.re, x.2.2.1.1.imI, x.2.2.1.1.imJ, x.2.2.1.1.imK,
    x.2.2.1.2.re, x.2.2.1.2.imI, x.2.2.1.2.imJ, x.2.2.1.2.imK,
    x.2.2.2.1.1.re, x.2.2.2.1.1.imI, x.2.2.2.1.1.imJ, x.2.2.2.1.1.imK,
    x.2.2.2.1.2.re, x.2.2.2.1.2.imI, x.2.2.2.1.2.imJ, x.2.2.2.1.2.imK,
    x.2.2.2.2.1.re, x.2.2.2.2.1.imI, x.2.2.2.2.1.imJ, x.2.2.2.2.1.imK,
    x.2.2.2.2.2.re, x.2.2.2.2.2.imI, x.2.2.2.2.2.imJ, x.2.2.2.2.2.imK])
  map_add' x y := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [Prod.fst_add, Prod.snd_add]; ring
    · fin_cases i <;> first | rfl | (simp; ring)
  map_smul' a x := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    · fin_cases i <;> first | rfl | (simp; ring)

variable (k : Type u) [Field k] [CharZero k]

theorem modelMap_form (x y : k × k × Oct k × Oct k × Oct k) :
    (spinModel (sumSquares k 25)).B (modelMap k x) (modelMap k y) = (albertModel k).B x y := by
  have hn : ∀ x y, (compEight k).n x y = Oct.form k x y := fun x y => rfl
  change _ = hermForm (compEight k) x y
  rw [hermForm_apply, spinModel_B, qform_sumSquares, hn, hn, hn]
  simp only [Oct.form_apply, quatForm_apply]
  simp only [modelMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
  ring

/-- Remark 5.1: the trace forms of the unitizations of the two models of Example 5.1 are isometric,
by a map that sends `e` to `e`. The paper states it over `ℝ`; it holds over every field of
characteristic zero. -/
theorem traceForms_isometric :
    ∃ φ : (albertModel k).J ≃ₗ[k] (spinModel (sumSquares k 25)).J, φ 1 = 1 ∧
      ∀ z w, (spinModel (sumSquares k 25)).traceForm (φ z) (φ w) =
        (albertModel k).traceForm z w := by
  let φ : (albertModel k).J →ₗ[k] (spinModel (sumSquares k 25)).J :=
    { toFun := fun z => ⟨z.re, modelMap k z.im⟩
      map_add' := fun z w => by
        ext1
        · rfl
        · exact map_add _ _ _
      map_smul' := fun a z => by
        ext1
        · rfl
        · exact map_smul _ _ _ }
  have h : ∀ z w, (spinModel (sumSquares k 25)).traceForm (φ z) (φ w) =
      (albertModel k).traceForm z w := fun z w => by
    rw [traceForm_apply, traceForm_apply, ← modelMap_form]
    rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine ((albertModel k).traceForm_nondegenerate (albertModel_nondegenerate k)).1 x fun y => ?_
    rw [← h, hx, map_zero, LinearMap.zero_apply]
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq φ hinj ?_, ?_, h⟩
  · rw [J.finrank_eq, J.finrank_eq, finrank_albertModel]; simp
  · refine J.ext rfl (map_zero (modelMap k))

end Hostile

section Real

variable {V : Type v} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-- If `B` is positive definite then so is the trace form of `J`. -/
theorem traceForm_pos (hB : ∀ x, x ≠ 0 → 0 < E.B x x) {z : E.J} (hz : z ≠ 0) :
    0 < E.traceForm z z := by
  rw [traceForm_apply]
  by_cases h : z.im = 0
  · have h1 : z.re ≠ 0 := fun h1 => hz (J.ext h1 h)
    rw [h, map_zero, add_zero]
    have := mul_self_pos.2 h1
    linarith
  · have h1 := hB _ h
    have h2 := mul_self_nonneg z.re
    linarith

/-- If `B` is positive definite then `J` is formally real: a sum of squares vanishes only if every
term does. -/
theorem formally_real (hB : ∀ x, x ≠ 0 → 0 < E.B x x) {ι : Type*} (s : Finset ι) (z : ι → E.J)
    (h : ∑ i ∈ s, z i * z i = 0) : ∀ i ∈ s, z i = 0 := by
  have h1 : ∑ i ∈ s, E.traceForm (z i) (z i) = 0 := by
    simp only [traceForm_eq_tr]
    rw [← map_sum, h, map_zero]
  have h2 : ∀ i ∈ s, 0 ≤ E.traceForm (z i) (z i) := fun i _ => by
    by_cases hz : z i = 0
    · rw [hz, map_zero]
    · exact (traceForm_pos hB hz).le
  intro i hi
  by_contra hz
  exact (traceForm_pos hB hz).ne' ((Finset.sum_eq_zero_iff_of_nonneg h2).1 h1 i hi)

lemma spinModel_pos (x : ℝ × (Fin 25 → ℝ)) (hx : x ≠ 0) :
    0 < (spinModel (sumSquares ℝ 25)).B x x := by
  rw [spinModel_B, qform_sumSquares]
  have h1 : 0 ≤ ∑ i, x.2 i * x.2 i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_cases h : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h h2)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h2
    have h3 : 0 < ∑ i, x.2 i * x.2 i := Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
    rw [h]; linarith
  · have h3 := mul_self_pos.2 h
    linarith

/-- Remark 5.1 (What the cubic axioms cannot see). Over `ℝ` take the two models of Example 5.1, for
the sum of 25 squares and for the octonions of the sum of eight squares. Both unitizations have
dimension 27 and degree 3, are formally real and have isometric trace forms, which are positive
definite. By `unitization` both satisfy the identities of a cubic norm structure. One is an Albert
algebra and the other is not. -/
theorem hostile_control :
    (finrank ℝ (albertModel ℝ).J = 27 ∧ finrank ℝ (spinModel (sumSquares ℝ 25)).J = 27) ∧
    (genericDegree ℝ (albertModel ℝ).J = 3 ∧
      genericDegree ℝ (spinModel (sumSquares ℝ 25)).J = 3) ∧
    ((∀ (s : Finset ℕ) (z : ℕ → (albertModel ℝ).J), ∑ i ∈ s, z i * z i = 0 → ∀ i ∈ s, z i = 0) ∧
      ∀ (s : Finset ℕ) (z : ℕ → (spinModel (sumSquares ℝ 25)).J),
        ∑ i ∈ s, z i * z i = 0 → ∀ i ∈ s, z i = 0) ∧
    (∃ φ : (albertModel ℝ).J ≃ₗ[ℝ] (spinModel (sumSquares ℝ 25)).J, φ 1 = 1 ∧
      ∀ z w, (spinModel (sumSquares ℝ 25)).traceForm (φ z) (φ w) =
        (albertModel ℝ).traceForm z w) ∧
    (∀ z, z ≠ 0 → 0 < (albertModel ℝ).traceForm z z) ∧
    IsAlbert ℝ (albertModel ℝ).J ∧ ¬ IsAlbert ℝ (spinModel (sumSquares ℝ 25)).J := by
  have d1 := finrank_albertModel ℝ
  have d2 : finrank ℝ (ℝ × (Fin 25 → ℝ)) = 26 := (spin_branch_occurs ℝ).2.1
  have hs := spinModel_nondegenerate _ (sumSquares_nondegenerate (k := ℝ) 25)
  have hinj : Function.Injective (modelMap ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine (albertModel_nondegenerate ℝ).1 x fun y => ?_
    rw [← modelMap_form, hx, map_zero, LinearMap.zero_apply]
  have p : ∀ x, x ≠ 0 → 0 < (albertModel ℝ).B x x := fun x hx => by
    rw [← modelMap_form]
    exact spinModel_pos _ fun h => hx (hinj (by rw [h, map_zero]))
  refine ⟨⟨by rw [J.finrank_eq, d1], by rw [J.finrank_eq, d2]⟩,
    ⟨genericDegree_eq_three (albertModel_nondegenerate ℝ) (by omega),
      genericDegree_eq_three hs (by omega)⟩,
    ⟨fun s z h => formally_real p s z h, fun s z h => formally_real spinModel_pos s z h⟩,
    traceForms_isometric ℝ, fun z hz => traceForm_pos p hz, (albert_branch_occurs ℝ).2.2.1,
    (spin_branch_occurs ℝ).2.2.not_isAlbert⟩

end Real

/-! ### Remark 7.1 -/

/-- Remark 7.1 (A trace that is not the trace): on `k ⊕ J_spin(W, q)` with `dim W = 25` the trace of
the multiplication by `z` is not proportional to the generic trace `z₁ + Tr_spin(z₂)`, where
`Tr_spin(a1 + u) = 2a`. -/
theorem trace_not_proportional {k W : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (Q : QuadraticForm k W) (hW : finrank k W = 25) :
    ¬ ∃ c : k, ∀ z : k × JSpin Q,
      trace k _ (LinearMap.mulLeft k z) = c * (z.1 + 2 * z.2.re) := by
  rintro ⟨c, h⟩
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  rw [trace_mulLeft, hW] at h1 h2
  simp only [JSpin.zero_re, JSpin.one_re] at h1 h2
  have h3 : (24 : k) = 0 := by push_cast at h2; linear_combination h2 - 2 * h1
  norm_num at h3

end EiconalAlgebra
