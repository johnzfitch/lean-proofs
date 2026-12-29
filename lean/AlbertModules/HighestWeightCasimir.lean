/-
"The Weight-Four Datum", Lemma 3.2: the Casimir operator of `V_λ` is `|λ + ρ|² - |ρ|²`.

`WeightFourDatum/Weyl.lean` has the number `|λ + ρ|² - |ρ|²` for `λ = n₁ ω₁ + … + n₄ ω₄` as
`Weyl.cas n`, and its table. Here it is proved that the Casimir operator `-∑_C T_C T_C` is this
number on every module with the highest weight `λ` (`HasHighestWeight.casimir_eq`). The Casimir
operator commutes with the action (`casimir_comm`), so its eigenspace that contains the highest
weight vector is a stable subspace of the irreducible module `ℂ ⊗ V_λ`, and on the highest weight
vector the value is `(λ + 2ρ, λ)` (`casimir_top`).
-/
import AlbertModules.HighestWeight

namespace AlbertModules

noncomputable section

open EiconalAlgebra EiconalAlgebra.MetricAlgebra WeightFourDatum
open Module (Basis finrank End)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Casimir operator commutes with the action. -/
theorem casimir_comm {k V W : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] {E : EiconalAlgebra k V}
    (hB : E.B.Nondegenerate) {φ : End k V →ₗ[k] End k W} (hφ : IsRep E φ) (x y : V) :
    φ (E.delta x y) * casimir hB φ = casimir hB φ * φ (E.delta x y) := by
  let e := Module.finBasis k V
  let f := E.B.dualBasis hB e
  let D := E.delta x y
  let F : V →ₗ[k] V →ₗ[k] End k W := (deltaL E).compr₂ φ
  have hF : ∀ a b, φ (E.delta a b) = F a b := fun _ _ => rfl
  have hD : ∀ a b, φ D * F a b = F a b * φ D + (F (D a) b + F a (D b)) := fun a b => by
    have h1 := hφ x y a b
    rw [mul_delta hB (delta_mem_kerDefect hB x y), map_add] at h1
    rw [← hF, ← hF, ← hF, h1]
    abel
  have hs : ∀ a b, E.B (D a) b = E.B a ((-D) b) := fun a b => by
    rw [mem_so.1 (E.delta_mem x y), LinearMap.neg_apply, map_neg]
  have h1 : ∀ j, ∑ i, F (D (e i)) (e j) * F (f i) (f j) = -∑ i, F (e i) (e j) * F (D (f i)) (f j) :=
    fun j => by
      have h2 := sum_adj hB e hs ((LinearMap.mul k (End k W)).compl₁₂ (F.flip (e j)) (F.flip (f j)))
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
        LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib] at h2
      exact h2
  have h3 : ∀ i, ∑ j, F (e i) (D (e j)) * F (f i) (f j) = -∑ j, F (e i) (e j) * F (f i) (D (f j)) :=
    fun i => by
      have h2 := sum_adj hB e hs ((LinearMap.mul k (End k W)).compl₁₂ (F (e i)) (F (f i)))
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.neg_apply, map_neg,
        Finset.sum_neg_distrib] at h2
      exact h2
  have h4 : ∀ i j, φ D * (F (e i) (e j) * F (f i) (f j)) = F (e i) (e j) * F (f i) (f j) * φ D +
      ((F (D (e i)) (e j) * F (f i) (f j) + F (e i) (e j) * F (D (f i)) (f j)) +
        (F (e i) (D (e j)) * F (f i) (f j) + F (e i) (e j) * F (f i) (D (f j)))) := fun i j => by
    rw [← mul_assoc, hD, add_mul, mul_assoc, hD]
    noncomm_ring
  rw [casimir_eq hB e, mul_smul_comm, smul_mul_assoc, casSum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, hF]
  change ∑ i, ∑ j, φ D * (F (e i) (e j) * F (f i) (f j)) = _
  simp only [h4, Finset.sum_add_distrib]
  have h5 : ∑ i, ∑ j, F (D (e i)) (e j) * F (f i) (f j) +
      ∑ i, ∑ j, F (e i) (e j) * F (D (f i)) (f j) = 0 := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => F (e i) (e j) * F (D (f i)) (f j)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by rw [h1, neg_add_cancel]
  have h6 : ∑ i, ∑ j, F (e i) (D (e j)) * F (f i) (f j) +
      ∑ i, ∑ j, F (e i) (e j) * F (f i) (D (f j)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by rw [h3, neg_add_cancel]
  rw [h5, h6, add_zero, add_zero]
  rfl

/-- `(λ + 2ρ, λ) = |λ + ρ|² - |ρ|²`. -/
lemma casN_wt (n : Fin 4 → ℤ) : (casN (Weyl.wt n) : ℚ) / 4 = Weyl.cas n := by
  have h : ∀ j, (Weyl.wt (n + Weyl.rho) j : ℤ) = Weyl.wt n j + weylVec j := fun j => by
    fin_cases j <;> simp [Weyl.wt, Weyl.om, Weyl.rho, weylVec, Fin.sum_univ_four] <;> ring
  have h' : ∀ j : Fin 4, (Weyl.wt Weyl.rho j : ℤ) = weylVec j := by decide +kernel
  simp only [Weyl.cas, Weyl.ip, Weyl.dot, h, h', casN, Fin.sum_univ_four]
  push_cast
  ring

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Lemma 3.2 of "The Weight-Four Datum", the formula for the Casimir operator: on a module with the
highest weight `λ = n₁ ω₁ + … + n₄ ω₄` it is `|λ + ρ|² - |ρ|²`. The operator is `-∑_C T_C T_C` for
an orthonormal basis of `𝔣₄` (`casimir_ofRep`). -/
theorem HasHighestWeight.casimir_eq {φ : End ℝ V →ₗ[ℝ] End ℝ W} (hφ : IsRep realE φ)
    {S : Submodule ℝ W} {n : Fin 4 → ℤ} (h : HasHighestWeight φ S n) :
    ∀ u ∈ S, casimir realE_nondegenerate φ u = (Weyl.cas n : ℝ) • u := by
  have hB := baseChange_nondegenerate ℂ realE_nondegenerate
  obtain ⟨b, hb⟩ := exists_splitBasis_complex
  obtain ⟨v, h1, h2, h3, h4, -⟩ := h.top_line b hb
  have h5 := casimir_top hb hB (hφ.extend ℂ) ((isTop_iff hb _ v).2 h3) h4
  have h6 : ((casN (Weyl.wt n) : ℂ) / 4) = ((Weyl.cas n : ℝ) : ℂ) := by
    rw [← casN_wt n]; push_cast; rfl
  rw [h6] at h5
  let N : Submodule ℂ (ℂ ⊗[ℝ] W) := S.baseChange ℂ ⊓
    (casimir hB (extRep ℂ φ)).eigenspace ((Weyl.cas n : ℝ) : ℂ)
  have hN : N = S.baseChange ℂ := by
    refine (h.irreducible N inf_le_left fun x y u hu => ⟨h.stable.extend ℂ x y u hu.1, ?_⟩
      ).resolve_left fun h0 => h2 ?_
    · have h7 := LinearMap.congr_fun (casimir_comm hB (hφ.extend ℂ) x y) u
      rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mem_eigenspace_iff.1 hu.2,
        map_smul] at h7
      exact Module.End.mem_eigenspace_iff.2 h7.symm
    · have h7 : v ∈ N := ⟨h1, Module.End.mem_eigenspace_iff.2 h5⟩
      rwa [h0, Submodule.mem_bot] at h7
  intro u hu
  have h7 : (1 : ℂ) ⊗ₜ[ℝ] u ∈ N := by
    rw [hN]; exact Submodule.tmul_mem_baseChange_of_mem 1 hu
  have h8 := Module.End.mem_eigenspace_iff.1 h7.2
  rw [casimir_extend ℂ realE_nondegenerate, LinearMap.baseChange_tmul] at h8
  have h9 := congrArg (TensorProduct.lid ℝ W ∘ Complex.reLm.rTensor W) h8
  simpa [TensorProduct.smul_tmul'] using h9

end

end AlbertModules
