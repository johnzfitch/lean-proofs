/-
"The Weight-Four Datum", Section 2.2, and "Eiconal Algebras in Dimension Twenty-Six", Section 9: the
adjoint module of the Lie algebra of type `F₄`, with its weights.

A module `W` with an equivariant bilinear map `D : V × V → W` and an injective linear map `j` to the
operators on `V` with `j(D(x, y)) = δ(x, y)` is a copy of the adjoint module (`IsDerModel`). The
examples are `𝔣₄` with the maps `D_{x,y}` and the Lie algebra `ker D_c` of the derivations. The
vectors `D(bₚ, b_q)` of a split basis span `K ⊗ W`. Their weights are zero and the 48 roots, and the
vectors with the same root as weight are proportional. The only one of these weights `μ` with
`(μ + 2ρ, μ) = 18` is `ω₁` (`scan_der`). So a stable subspace `N ≠ 0` on which the Casimir operator
is 18 contains `D(b₂, b₃)` (`IsDerModel.mem_of_stable`). In the same way a sum of two of the
weights with `(μ + 2ρ, μ) = 40` is `2ω₁` (`scan_der_der`). This gives the vector
`m(D(b₂, b₃), D(b₂, b₃))` in stable subspaces of a module that is spanned by an equivariant product
`m` of two adjoint modules (`IsDerModel.mem_of_stable_mul`).
-/
import AlbertModules.RootVectors
import AlbertModules.Tensors

namespace AlbertModules

/-! ### The 49 weights -/

/-- The weights of the adjoint module, multiplied by 2: zero, the positive roots and the negative
roots. -/
def rootW (r : ℕ) : Fin 4 → ℤ :=
  bif r == 0 then 0 else bif Nat.ble r 24 then posRoot (r - 1) else -posRoot (r - 25)

lemma rootW_roots : ∀ i : Fin 24, posRoot i = rootW (i + 1) ∧ -posRoot i = rootW (i + 25) := by
  decide +kernel

lemma scan_der : ∀ r : Fin 49, casN (rootW r) = 72 → r = 13 := by decide +kernel

lemma scan_der_der : ∀ r s : Fin 49, casN (rootW r + rootW s) = 160 → r = 13 ∧ s = 13 := by
  decide +kernel

lemma scan_der_V : ∀ (r : Fin 49) (k : Fin 26), casN (rootW r + wtV k) = 128 → r = 13 ∧ k = 2 := by
  decide +kernel

lemma abs_rootW_le : ∀ (r : Fin 49) (j : Fin 4), |rootW r j| ≤ 2 := by decide +kernel

open EiconalAlgebra EiconalAlgebra.MetricAlgebra
open Module (Basis finrank End)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Copies of the adjoint module -/

section

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- `W` is a copy of the Lie algebra that is spanned by the operators `δ(x, y)`: the bilinear map
`D` is equivariant, its values span `W`, and the injective map `j` takes `D(x, y)` to `δ(x, y)`. -/
structure IsDerModel (E : EiconalAlgebra k V) (φ : End k V →ₗ[k] End k W) (D : V →ₗ[k] V →ₗ[k] W)
    (j : W →ₗ[k] End k V) : Prop where
  injective : Function.Injective j
  apply : ∀ x y, j (D x y) = E.delta x y
  equivariant : IsEquivariant E LinearMap.id LinearMap.id φ D
  span : ⊤ ≤ Submodule.map₂ D ⊤ ⊤

variable {E : EiconalAlgebra k V} {φ : End k V →ₗ[k] End k W} {D : V →ₗ[k] V →ₗ[k] W}
  {j : W →ₗ[k] End k V} [CharZero k] [FiniteDimensional k V] {K : Type*} [Field K] [Algebra k K]

variable (K) in
/-- The extension of `j` to a map `K ⊗ W → End (K ⊗ V)`. -/
noncomputable def extEnd (j : W →ₗ[k] End k V) : K ⊗[k] W →ₗ[K] End K (K ⊗[k] V) :=
  (isBaseChange_end k V K).equiv.toLinearMap ∘ₗ j.baseChange K

omit [CharZero k] in
lemma extEnd_tmul (a : K) (w : W) : extEnd K j (a ⊗ₜ w) = a • (j w).baseChange K := by
  rw [extEnd, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  exact (isBaseChange_end k V K).equiv_tmul a (j w)

omit [CharZero k] in
lemma extEnd_injective (hj : Function.Injective j) : Function.Injective (extEnd K j) :=
  (isBaseChange_end k V K).equiv.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := K) j hj)

lemma IsDerModel.extEnd_apply (hD : IsDerModel E φ D j) (x y : K ⊗[k] V) :
    extEnd K j (extBil K D x y) = (E.baseChange K).delta x y := by
  rw [← deltaL_apply]
  induction x with
  | add x x' h h' => rw [map_add, LinearMap.add_apply, map_add, h, h', map_add]; rfl
  | tmul a x =>
  induction y with
  | add y y' h h' => rw [map_add, map_add, h, h', map_add]
  | tmul c y => rw [extBil_tmul, extEnd_tmul, hD.apply, deltaL_apply, delta_tmul]

/-- A linear relation between two operators `δ` holds for the elements of the module too. -/
lemma IsDerModel.eq_smul (hD : IsDerModel E φ D j) {x y x' y' : K ⊗[k] V} {a : K}
    (h : (E.baseChange K).delta x y = a • (E.baseChange K).delta x' y') :
    extBil K D x y = a • extBil K D x' y' :=
  extEnd_injective hD.injective (by rw [map_smul, hD.extEnd_apply, hD.extEnd_apply, h])

lemma IsDerModel.eq_zero (hD : IsDerModel E φ D j) {x y : K ⊗[k] V}
    (h : (E.baseChange K).delta x y = 0) : extBil K D x y = 0 :=
  extEnd_injective hD.injective (by rw [map_zero, hD.extEnd_apply, h])

variable [CharZero K] {b : Basis (Fin 26) K (K ⊗[k] V)}
  (h : IsSplitBasis (E.baseChange K).toMetricAlgebra b)

include h in
/-- The vectors `D(bₚ, b_q)` of a split basis span `K ⊗ W`, and their weights are the sums of the
weights of the arguments. -/
lemma IsDerModel.weightSpan (hD : IsDerModel E φ D j) :
    WeightSpan (E.baseChange K) b (extRep K φ) ⊤
      (fun p : Fin 26 × Fin 26 => extBil K D (b p.1) (b p.2)) fun p => wtV p.1 + wtV p.2 := by
  have h3 := map₂_extend K hD.span
  simp only [Submodule.baseChange_top] at h3
  have h4 := (hD.equivariant.extend K).weightSpan h3 (weightSpan_ext h) (weightSpan_ext h)
  exact h4

include h in
/-- The weight of `D(bₚ, b_q)` is zero or a root, or the vector is zero. -/
lemma IsDerModel.weight_cases (hD : IsDerModel E φ D j) (p q : Fin 26) :
    extBil K D (b p) (b q) = 0 ∨ ∃ r : Fin 49, wtV p + wtV q = rootW r := by
  rcases lt_trichotomy (ht2 p q) 0 with h1 | h1 | h1
  · rcases delta_of_neg h p q h1 with h2 | ⟨i, h2, -⟩
    · exact .inl (hD.eq_zero h2)
    · exact .inr ⟨⟨i + 25, by omega⟩, h2.trans (rootW_roots i).2⟩
  · have h2 := allB_iff.1 (allB_iff.1 ht_check p p.2) q q.2
    rw [h1, beq_self_eq_true, Bool.cond_true] at h2
    exact .inr ⟨0, funext fun j => eq_of_beq (allB_iff.1 h2 j j.2)⟩
  · rcases delta_of_pos h p q h1 with h2 | ⟨i, h2, -⟩
    · exact .inl (hD.eq_zero h2)
    · exact .inr ⟨⟨i + 1, by omega⟩, h2.trans (rootW_roots i).1⟩

include h in
/-- The vectors `D(bₚ, b_q)` of weight `ω₁` are multiples of `D(b₂, b₃)`. -/
lemma IsDerModel.eq_smul_top (hD : IsDerModel E φ D j) {p q : Fin 26}
    (hpq : wtV p + wtV q = rootW 13) :
    ∃ a : K, extBil K D (b p) (b q) = a • extBil K D (b 2) (b 3) := by
  obtain ⟨a, ha⟩ := delta_root h 12 p q hpq
  have h1 : rootE (E.baseChange K) b (12 : Fin 24) = (E.baseChange K).delta (b 2) (b 3) := by
    rw [rootE, ← ext_coe b 2, ← ext_coe b 3]; rfl
  rw [h1] at ha
  exact ⟨a, hD.eq_smul ha⟩

include h in
lemma IsDerModel.isScan (hD : IsDerModel E φ D j) :
    IsScan (E.baseChange K) b (extRep K φ) ⊤ 18 (extBil K D (b 2) (b 3)) := by
  refine (hD.weightSpan h).isScan (fun p l => ?_) fun p hp => ?_
  · have h1 := abs_wtV_le p.1 l
    have h2 := abs_wtV_le p.2 l
    simp only [Pi.add_apply]
    rw [abs_le] at h1 h2 ⊢
    omega
  · rcases hD.weight_cases h p.1 p.2 with h1 | ⟨r, h1⟩
    · rw [h1]; exact Submodule.zero_mem _
    · rw [h1] at hp
      rw [scan_der r (by rw [hp]; norm_num)] at h1
      obtain ⟨a, ha⟩ := hD.eq_smul_top h h1
      rw [ha]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

include h in
/-- A stable subspace `N ≠ 0` of the adjoint module on which the Casimir operator is 18 contains the
vector `D(b₂, b₃)` of a split basis, and this vector is not zero. -/
theorem IsDerModel.mem_of_stable [IsAlgClosed K] (hD : IsDerModel E φ D j)
    (hB : (E.baseChange K).B.Nondegenerate) (hφ : IsRep E φ) {N : Submodule K (K ⊗[k] W)}
    (hN : N ≠ ⊥) (hst : Stable (E.baseChange K) (extRep K φ) N)
    (hc : ∀ u ∈ N, casimir hB (extRep K φ) u = (18 : K) • u) :
    extBil K D (b 2) (b 3) ∈ N ∧ extBil K D (b 2) (b 3) ≠ 0 :=
  (hD.isScan h).mem h hB (hφ.extend K) le_top hN hst fun u hu => by rw [hc u hu]; norm_num

/-! ### Products of two adjoint modules -/

variable {W' : Type*} [AddCommGroup W'] [Module k W'] {φ' : End k V →ₗ[k] End k W'}
  {m : W →ₗ[k] W →ₗ[k] W'} (hm : IsEquivariant E φ φ φ' m)
  (htop : (⊤ : Submodule k W') ≤ Submodule.map₂ m ⊤ ⊤)

include h hm htop in
lemma IsDerModel.weightSpan_mul (hD : IsDerModel E φ D j) :
    WeightSpan (E.baseChange K) b (extRep K φ') ⊤
      (fun p : (Fin 26 × Fin 26) × (Fin 26 × Fin 26) => extBil K m
        (extBil K D (b p.1.1) (b p.1.2)) (extBil K D (b p.2.1) (b p.2.2)))
      fun p => (wtV p.1.1 + wtV p.1.2) + (wtV p.2.1 + wtV p.2.2) := by
  have h3 := map₂_extend K htop
  simp only [Submodule.baseChange_top] at h3
  have h4 := (hm.extend K).weightSpan h3 (hD.weightSpan h) (hD.weightSpan h)
  exact h4

include h hm htop in
lemma IsDerModel.isScan_mul (hD : IsDerModel E φ D j) :
    IsScan (E.baseChange K) b (extRep K φ') ⊤ 40
      (extBil K m (extBil K D (b 2) (b 3)) (extBil K D (b 2) (b 3))) := by
  refine (hD.weightSpan_mul h hm htop).isScan (fun p l => ?_) fun p hp => ?_
  · have h1 := abs_wtV_le p.1.1 l
    have h2 := abs_wtV_le p.1.2 l
    have h3 := abs_wtV_le p.2.1 l
    have h4 := abs_wtV_le p.2.2 l
    simp only [Pi.add_apply]
    rw [abs_le] at h1 h2 h3 h4 ⊢
    omega
  · rcases hD.weight_cases h p.1.1 p.1.2 with h1 | ⟨r, h1⟩
    · rw [h1, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    rcases hD.weight_cases h p.2.1 p.2.2 with h2 | ⟨s, h2⟩
    · rw [h2, map_zero]; exact Submodule.zero_mem _
    rw [h1, h2] at hp
    obtain ⟨hr, hs⟩ := scan_der_der r s (by rw [hp]; norm_num)
    rw [hr] at h1
    rw [hs] at h2
    obtain ⟨a, ha⟩ := hD.eq_smul_top h h1
    obtain ⟨c, hc⟩ := hD.eq_smul_top h h2
    rw [ha, hc, map_smul, map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

include h hm htop in
/-- Let `W'` be spanned by an equivariant product `m` of two adjoint modules. A stable subspace
`N ≠ 0` of `K ⊗ W'` on which the Casimir operator is 40 contains the vector `m(D, D)` with
`D = D(b₂, b₃)` for a split basis, and this vector is not zero. -/
theorem IsDerModel.mem_of_stable_mul [IsAlgClosed K] (hD : IsDerModel E φ D j)
    (hB : (E.baseChange K).B.Nondegenerate) (hφ : IsRep E φ') {N : Submodule K (K ⊗[k] W')}
    (hN : N ≠ ⊥) (hst : Stable (E.baseChange K) (extRep K φ') N)
    (hc : ∀ u ∈ N, casimir hB (extRep K φ') u = (40 : K) • u) :
    extBil K m (extBil K D (b 2) (b 3)) (extBil K D (b 2) (b 3)) ∈ N ∧
      extBil K m (extBil K D (b 2) (b 3)) (extBil K D (b 2) (b 3)) ≠ 0 :=
  (hD.isScan_mul h hm htop).mem h hB (hφ.extend K) le_top hN hst fun u hu => by
    rw [hc u hu]; norm_num

/-! ### Products of the adjoint module and `V` -/

variable {n : W →ₗ[k] V →ₗ[k] W'} (hn : IsEquivariant E φ LinearMap.id φ' n)
  (ntop : (⊤ : Submodule k W') ≤ Submodule.map₂ n ⊤ ⊤)

include h hn ntop in
/-- Let `W'` be spanned by an equivariant product `n` of the adjoint module and `V`. The vectors
`n(D(bₚ, b_q), b_l)` span `K ⊗ W'`, and those of a weight `μ` with `(μ + 2ρ, μ) = 32` are multiples
of `n(D(b₂, b₃), b₂)`. -/
lemma IsDerModel.isScan_V (hD : IsDerModel E φ D j) :
    IsScan (E.baseChange K) b (extRep K φ') ⊤ 32
      (extBil K n (extBil K D (b 2) (b 3)) (b 2)) := by
  have h3 := map₂_extend K ntop
  simp only [Submodule.baseChange_top] at h3
  have h4 := (hn.extend K).weightSpan h3 (hD.weightSpan h) (weightSpan_ext h)
  refine h4.isScan (fun p l => ?_) fun p hp => ?_
  · have h1 := abs_wtV_le p.1.1 l
    have h2 := abs_wtV_le p.1.2 l
    have h3 := abs_wtV_le p.2 l
    simp only [Pi.add_apply]
    rw [abs_le] at h1 h2 h3 ⊢
    omega
  · rcases hD.weight_cases h p.1.1 p.1.2 with h1 | ⟨r, h1⟩
    · rw [h1, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    rw [h1] at hp
    obtain ⟨hr, hs⟩ := scan_der_V r p.2 (by rw [hp]; norm_num)
    rw [hr] at h1
    obtain ⟨a, ha⟩ := hD.eq_smul_top h h1
    rw [ha, hs, map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end

end AlbertModules
