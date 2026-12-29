/-
Section 10 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": Construction 10.1,
the group in which the off-structure channels exponentiate.

`𝓑_R` is the image of `R` in `End(V)` under `θ ↦ (z ↦ A_R(θ, z))`. By the equivariance of the
returns it is stable under conjugation with `F₄`, so the semidirect product `F₄ ⋉ (𝓑₂₇₃ ⊕ 𝓑₃₂₄)`
is defined. The block matrices are operators on `V × V`.
-/
import AlbertEdgeTransport.BlockParts
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Abel

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open scoped RealInnerProductSpace

/-- `θ ↦ (z ↦ A_R(θ, z))` on the constituent `R`. -/
noncomputable def retMap (i : Fin 5) : (R i).toSubmodule →ₗ[ℝ] Module.End ℝ V where
  toFun θ := { toFun := fun z => AR i (θ ⊗ₜ z)
               map_add' := fun x y => by rw [tmul_add, map_add]
               map_smul' := fun r x => by rw [tmul_smul, map_smul]; rfl }
  map_add' θ η := LinearMap.ext fun z => by
    change AR i ((θ + η) ⊗ₜ z) = AR i (θ ⊗ₜ z) + AR i (η ⊗ₜ z)
    rw [add_tmul, map_add]
  map_smul' r θ := LinearMap.ext fun z => by
    change AR i ((r • θ) ⊗ₜ z) = r • AR i (θ ⊗ₜ z)
    rw [← TensorProduct.smul_tmul', map_smul]

/-- `𝓑_R ⊆ End(V)`, the image of the constituent `R`. -/
noncomputable def calB (i : Fin 5) : Submodule ℝ (Module.End ℝ V) := LinearMap.range (retMap i)

/-- `𝓑 = 𝓑₂₇₃ ⊕ 𝓑₃₂₄`. -/
noncomputable def calBoff : Submodule ℝ (Module.End ℝ V) := calB 3 ⊔ calB 4

/-- The action of `F₄` on `End(V)` by conjugation. -/
noncomputable def conjV (g : F4) : Module.End ℝ V ≃ₗ[ℝ] Module.End ℝ V :=
  LinearEquiv.conj (F4.onV g).toLinearEquiv

lemma conjV_apply (g : F4) (A : Module.End ℝ V) (x : V) :
    conjV g A x = F4.onV g (A (F4.onV g⁻¹ x)) := rfl

lemma conjV_retMap (g : F4) (i : Fin 5) (θ : (R i).toSubmodule) :
    conjV g (retMap i θ) = retMap i (rhoR i g θ) := by
  refine LinearMap.ext fun x => ?_
  have h := LinearMap.congr_fun ((AR i).isIntertwining' g) (θ ⊗ₜ F4.onV g⁻¹ x)
  change AR i (rhoR i g θ ⊗ₜ F4.onV g (F4.onV g⁻¹ x)) = F4.onV g (AR i (θ ⊗ₜ F4.onV g⁻¹ x)) at h
  rw [F4.onV_apply_inv] at h
  exact h.symm

lemma R_eq_range (i : Fin 5) : (R i).toSubmodule = LinearMap.range (Pr i) := by
  refine Submodule.ext fun θ => ⟨fun h => ⟨θ, mem_R.1 h⟩, ?_⟩
  rintro ⟨η, rfl⟩
  exact Pr_mem_R i η

/-- The images `𝓑_R` are stable under conjugation by `F₄`, the returns are injective on their
constituents, and `𝓑₂₇₃ ∩ 𝓑₃₂₄ = 0`; so the sum `𝓑` is direct, of dimension `273 + 324`. -/
theorem calB_props :
    (∀ (g : F4) i, ∀ A ∈ calB i, conjV g A ∈ calB i) ∧
    (∀ g : F4, ∀ A ∈ calBoff, conjV g A ∈ calBoff) ∧
    (∀ i, Function.Injective (retMap i)) ∧ Disjoint (calB 3) (calB 4) ∧
    Module.finrank ℝ (calB 3) = 273 ∧ Module.finrank ℝ (calB 4) = 324 ∧
    Module.finrank ℝ calBoff = 597 := by
  have h1 : ∀ (g : F4) i, ∀ A ∈ calB i, conjV g A ∈ calB i := by
    rintro g i _ ⟨θ, rfl⟩
    exact ⟨_, (conjV_retMap g i θ).symm⟩
  have h2 : ∀ g : F4, ∀ A ∈ calBoff, conjV g A ∈ calBoff := by
    intro g A hA
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hA
    rw [map_add]
    exact Submodule.add_mem_sup (h1 g 3 b hb) (h1 g 4 c hc)
  have e : ∀ i (θ : (R i).toSubmodule), retMap i θ = tensorHom V V (θ : V ⊗[ℝ] V) := fun i θ => by
    refine LinearMap.ext fun z => ext_inner_right ℝ fun w => ?_
    change ⟪AR i (θ ⊗ₜ z), w⟫ = _
    rw [inner_AR, inner_tensorHom, ← Pr_symm, (mem_R.1 θ.2 : Pr i θ = θ)]
  have h3 : ∀ i, Function.Injective (retMap i) := fun i θ η h => by
    rw [e, e] at h
    exact Subtype.ext ((tensorHom V V).injective h)
  have h4 : Disjoint (calB 3) (calB 4) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨θ, rfl⟩ ⟨η, h⟩
    rw [e, e] at h
    have h5 : (η : V ⊗[ℝ] V) = θ := (tensorHom V V).injective h
    have h6 : Pr 3 (Pr 4 (η : V ⊗[ℝ] V)) = 0 := by
      have h7 := LinearMap.congr_fun (Pr_mul 3 4) (η : V ⊗[ℝ] V)
      rwa [ite_eq_right (by decide)] at h7
    rw [(mem_R.1 η.2 : Pr 4 η = η), h5, (mem_R.1 θ.2 : Pr 3 θ = θ)] at h6
    rw [e, h6, map_zero]
  have h5 : ∀ i, Module.finrank ℝ (calB i) = rk i := fun i => by
    rw [calB, LinearMap.finrank_range_of_inj (h3 i), R_eq_range, finrank_Pr]
  refine ⟨h1, h2, h3, h4, h5 3, h5 4, ?_⟩
  have h6 := Submodule.finrank_sup_add_finrank_inf_eq (calB 3) (calB 4)
  rw [h4.eq_bot, finrank_bot, h5, h5] at h6
  exact h6

/-- Conjugation with `F₄` on the additive group of `𝓑`. -/
noncomputable def conjB (g : F4) : calBoff ≃+ calBoff where
  toFun A := ⟨conjV g A, calB_props.2.1 g A A.2⟩
  invFun A := ⟨conjV g⁻¹ A, calB_props.2.1 g⁻¹ A A.2⟩
  left_inv A := Subtype.ext <| LinearMap.ext fun x => by
    change F4.onV g⁻¹ (F4.onV g (A.1 (F4.onV g⁻¹ (F4.onV g⁻¹⁻¹ x)))) = A.1 x
    rw [inv_inv, F4.onV_inv_apply, F4.onV_inv_apply]
  right_inv A := Subtype.ext <| LinearMap.ext fun x => by
    change F4.onV g (F4.onV g⁻¹ (A.1 (F4.onV g⁻¹⁻¹ (F4.onV g⁻¹ x)))) = A.1 x
    rw [inv_inv, F4.onV_apply_inv, F4.onV_apply_inv]
  map_add' A B := Subtype.ext (map_add (conjV g) A.1 B.1)

/-- The action of `F₄` on `𝓑` as a homomorphism into the automorphisms of the additive group. -/
noncomputable def actB : F4 →* MulAut (Multiplicative calBoff) where
  toFun g := AddEquiv.toMultiplicative (conjB g)
  map_one' := MulEquiv.ext fun _ => Subtype.ext <| LinearMap.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => Subtype.ext <| LinearMap.ext fun _ => rfl

/-- The group `Ĝ = F₄ ⋉ 𝓑` of Construction 10.1. An element has the components `left` in `𝓑` and
`right` in `F₄`. -/
abbrev Ghat : Type := Multiplicative calBoff ⋊[actB] F4

/-- The element `(g, B)` of `Ĝ`. -/
def Ghat.mk (g : F4) (A : calBoff) : Ghat := ⟨Multiplicative.ofAdd A, g⟩

/-- The block matrix `[[g, B g], [0, g]]` on `V × V`. -/
noncomputable def blockMat (g : F4) (A : Module.End ℝ V) : Module.End ℝ (V × V) :=
  LinearMap.prod
    ((F4.onV g).toLinearEquiv.toLinearMap ∘ₗ LinearMap.fst ℝ V V +
      A ∘ₗ (F4.onV g).toLinearEquiv.toLinearMap ∘ₗ LinearMap.snd ℝ V V)
    ((F4.onV g).toLinearEquiv.toLinearMap ∘ₗ LinearMap.snd ℝ V V)

lemma blockMat_apply (g : F4) (A : Module.End ℝ V) (x y : V) :
    blockMat g A (x, y) = (F4.onV g x + A (F4.onV g y), F4.onV g y) := rfl

/-- The strictly upper block matrix `[[0, B], [0, 0]]` on `V × V`. -/
noncomputable def shear (A : Module.End ℝ V) : Module.End ℝ (V × V) :=
  LinearMap.inl ℝ V V ∘ₗ A ∘ₗ LinearMap.snd ℝ V V

lemma shear_apply (A : Module.End ℝ V) (x y : V) : shear A (x, y) = (A y, 0) := rfl

lemma shear_sq (A : Module.End ℝ V) : shear A * shear A = 0 := LinearMap.ext fun p => by
  change (A 0, (0 : V)) = 0
  rw [map_zero]; rfl

lemma onV_faithful {g h : F4} (H : ∀ x : V, F4.onV g x = F4.onV h x) : g = h := by
  refine F4.ext fun x => ?_
  have h1 : x = (pi0 x : J) + (tr x / 3) • (1 : J) := by rw [coe_pi0]; module
  have h2 : g (pi0 x : J) = h (pi0 x : J) := congrArg Subtype.val (H (pi0 x))
  rw [h1, F4.map_add, F4.map_add, F4.map_smul, F4.map_smul, F4.map_one, F4.map_one, h2]

/-- **Construction 10.1.** The product of `Ĝ` is `(g, B)(h, C) = (g h, B + g C g⁻¹)`, and
`(g, B) ↦ [[g, B g], [0, g]]` is a faithful representation of `Ĝ` on `V ⊕ V`. The strictly upper
block has square zero, and for `g = 1` the block matrix is the exponential of the strictly upper
block. -/
theorem jet_extension :
    (∀ (g h : F4) (A C : calBoff), Ghat.mk g A * Ghat.mk h C = Ghat.mk (g * h) (A + conjB g C)) ∧
    (∃ ρ : Ghat →* Module.End ℝ (V × V), Function.Injective ρ ∧
      ∀ (g : F4) (A : calBoff), ρ (Ghat.mk g A) = blockMat g A) ∧
    ∀ A : calBoff, IsNilpotent (shear A) ∧ shear A * shear A = 0 ∧
      blockMat 1 A = 1 + shear A ∧
      LinearMap.toContinuousLinearMap (blockMat 1 A.1) =
        NormedSpace.exp (LinearMap.toContinuousLinearMap (shear A.1)) := by
  refine ⟨fun g h A C => rfl, ⟨{ toFun := fun p => blockMat p.right (Multiplicative.toAdd p.left).1
                                 map_one' := ?_
                                 map_mul' := ?_ }, ?_, fun g A => rfl⟩, fun A => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine LinearMap.ext fun ⟨x, y⟩ => ?_
    change (x + 0, y) = (x, y)
    rw [add_zero]
  · rintro ⟨A, g⟩ ⟨C, h⟩
    refine LinearMap.ext fun ⟨x, y⟩ => ?_
    change (F4.onV g (F4.onV h x) + ((Multiplicative.toAdd A).1 (F4.onV g (F4.onV h y)) +
      F4.onV g ((Multiplicative.toAdd C).1 (F4.onV g⁻¹ (F4.onV g (F4.onV h y))))),
      F4.onV g (F4.onV h y)) = (F4.onV g (F4.onV h x + (Multiplicative.toAdd C).1 (F4.onV h y)) +
        (Multiplicative.toAdd A).1 (F4.onV g (F4.onV h y)), F4.onV g (F4.onV h y))
    rw [F4.onV_inv_apply, map_add]
    congr 1
    abel
  · rintro ⟨A, g⟩ ⟨C, h⟩ hp
    have h1 : ∀ x y : V, blockMat g (Multiplicative.toAdd A).1 (x, y) =
        blockMat h (Multiplicative.toAdd C).1 (x, y) := fun x y => LinearMap.congr_fun hp (x, y)
    simp only [blockMat_apply, Prod.mk.injEq] at h1
    have h2 : ∀ x : V, F4.onV g x = F4.onV h x := fun x => (h1 0 x).2
    have h3 : g = h := onV_faithful h2
    subst h3
    have h4 : (Multiplicative.toAdd A).1 = (Multiplicative.toAdd C).1 := LinearMap.ext fun y => by
      have h5 := (h1 0 (F4.onV g⁻¹ y)).1
      rwa [F4.onV_apply_inv, add_right_inj] at h5
    have h5 : A = C := Subtype.ext h4
    rw [h5]
  · exact ⟨2, by rw [pow_two, shear_sq]⟩
  · exact shear_sq A.1
  · refine LinearMap.ext fun ⟨x, y⟩ => ?_
    change (x + A.1 y, y) = (x + A.1 y, y + 0)
    rw [add_zero]
  · have h1 : LinearMap.toContinuousLinearMap (shear A.1) ^ 2 = 0 :=
      ContinuousLinearMap.ext fun p => by
        rw [pow_two]; exact LinearMap.congr_fun (shear_sq A.1) p
    rw [NormedSpace.exp_eq_tsum ℝ]
    beta_reduce
    rw [tsum_eq_sum (s := range 2), sum_range_succ, sum_range_one]
    · refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
      simp only [Nat.factorial, Nat.cast_one, inv_one, pow_zero, pow_one, one_smul, mul_one]
      change (x + A.1 y, y) = (x + A.1 y, y + 0)
      rw [add_zero]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [pow_eq_zero_of_le hn h1, smul_zero]

end AlbertEdgeTransport
