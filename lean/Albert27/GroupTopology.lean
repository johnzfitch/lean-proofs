/-
"Albert 27", Section 2: topology of linear groups, for Definition 2.1.

The group `GL(M)` of a real vector space `M` of finite dimension carries the topology of the matrix
entries. The identity component of a subgroup `H` is a subgroup `idComp H`. A map into `M` is
treated through its coordinates: `WCont f` says that `φ ∘ f` is continuous for every linear form
`φ`, and `WDeriv f v t₀` that `φ ∘ f` has the derivative `φ v` at `t₀`. No norm on `M` is chosen.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Connected.Basic

namespace Albert27

open Module (Basis finrank)

noncomputable section

/-! ### The topology of the general linear group -/

section GL

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

variable (M) in
/-- The topology of `GL(M)` given by the matrix entries: the coarsest one for which `g ↦ φ (g z)` is
continuous for all `z` in `M` and all linear forms `φ`. -/
@[reducible] def glTop : TopologicalSpace (M ≃ₗ[ℝ] M) :=
  TopologicalSpace.induced (fun g (p : (M →ₗ[ℝ] ℝ) × M) => p.1 (g p.2)) inferInstance

attribute [local instance] glTop

lemma continuous_gl {X : Type*} [TopologicalSpace X] {f : X → M ≃ₗ[ℝ] M} :
    Continuous f ↔ ∀ (φ : M →ₗ[ℝ] ℝ) (z : M), Continuous fun t => φ (f t z) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  exact ⟨fun h φ z => h (φ, z), fun h p => h p.1 p.2⟩

lemma continuous_entry (φ : M →ₗ[ℝ] ℝ) (z : M) : Continuous fun g : M ≃ₗ[ℝ] M => φ (g z) :=
  continuous_gl.1 continuous_id φ z

lemma continuous_left_mul (g : M ≃ₗ[ℝ] M) : Continuous fun h : M ≃ₗ[ℝ] M => g * h :=
  continuous_gl.2 fun φ z => continuous_entry (φ ∘ₗ g.toLinearMap) z

private lemma comp_aux {H : Subgroup (M ≃ₗ[ℝ] M)} {g h : M ≃ₗ[ℝ] M}
    (hg : g ∈ connectedComponentIn (H : Set (M ≃ₗ[ℝ] M)) 1)
    (hh : h ∈ connectedComponentIn (H : Set (M ≃ₗ[ℝ] M)) 1) :
    g⁻¹ * h ∈ connectedComponentIn (H : Set (M ≃ₗ[ℝ] M)) 1 := by
  have h1 := (isPreconnected_connectedComponentIn (F := (H : Set (M ≃ₗ[ℝ] M))) (x := 1)).image
    (fun h => g⁻¹ * h) (continuous_left_mul g⁻¹).continuousOn
  refine h1.subset_connectedComponentIn ⟨g, hg, inv_mul_cancel g⟩ ?_ ⟨h, hh, rfl⟩
  rintro _ ⟨k, hk, rfl⟩
  exact H.mul_mem (H.inv_mem (connectedComponentIn_subset _ _ hg))
    (connectedComponentIn_subset _ _ hk)

/-- The identity component `H°` of a subgroup `H` of `GL(M)`. -/
def idComp (H : Subgroup (M ≃ₗ[ℝ] M)) : Subgroup (M ≃ₗ[ℝ] M) where
  carrier := connectedComponentIn (H : Set (M ≃ₗ[ℝ] M)) 1
  one_mem' := mem_connectedComponentIn H.one_mem
  inv_mem' {g} hg := by
    have := comp_aux hg (mem_connectedComponentIn H.one_mem)
    rwa [mul_one] at this
  mul_mem' {g h} hg hh := by
    have h1 := comp_aux hg (mem_connectedComponentIn H.one_mem)
    rw [mul_one] at h1
    have := comp_aux h1 hh
    rwa [inv_inv] at this

lemma mem_idComp {H : Subgroup (M ≃ₗ[ℝ] M)} {g : M ≃ₗ[ℝ] M} :
    g ∈ idComp H ↔ g ∈ connectedComponentIn (H : Set (M ≃ₗ[ℝ] M)) 1 := Iff.rfl

lemma idComp_le (H : Subgroup (M ≃ₗ[ℝ] M)) : idComp H ≤ H := connectedComponentIn_subset _ _

lemma idComp_mono {H H' : Subgroup (M ≃ₗ[ℝ] M)} (h : H ≤ H') : idComp H ≤ idComp H' :=
  connectedComponentIn_mono 1 h

lemma isPreconnected_idComp (H : Subgroup (M ≃ₗ[ℝ] M)) :
    IsPreconnected (idComp H : Set (M ≃ₗ[ℝ] M)) := isPreconnected_connectedComponentIn

/-- A connected subset of `H` through 1 lies in the identity component. -/
lemma subset_idComp {H : Subgroup (M ≃ₗ[ℝ] M)} {S : Set (M ≃ₗ[ℝ] M)} (hS : IsPreconnected S)
    (h1 : (1 : M ≃ₗ[ℝ] M) ∈ S) (h : S ⊆ H) : S ⊆ idComp H :=
  hS.subset_connectedComponentIn h1 h

/-- The points of a curve in `H` through 1 lie in the identity component. -/
lemma curve_mem_idComp {H : Subgroup (M ≃ₗ[ℝ] M)} {γ : ℝ → M ≃ₗ[ℝ] M} (hγ : Continuous γ)
    (h0 : γ 0 = 1) (h : ∀ t, γ t ∈ H) (t : ℝ) : γ t ∈ idComp H :=
  subset_idComp (isPreconnected_range hγ) ⟨0, h0⟩ (by rintro _ ⟨s, rfl⟩; exact h s) ⟨t, rfl⟩

end GL

/-! ### Continuity and derivatives through linear forms -/

section Weak

variable {X M M' M'' : Type*} [TopologicalSpace X] [AddCommGroup M] [Module ℝ M] [AddCommGroup M']
  [Module ℝ M'] [AddCommGroup M''] [Module ℝ M'']

/-- The coordinates of `f` are continuous. -/
def WCont (f : X → M) : Prop := ∀ φ : M →ₗ[ℝ] ℝ, Continuous fun t => φ (f t)

/-- The coordinates of `f` have the derivative `v` at `t₀`. -/
def WDeriv (f : ℝ → M) (v : M) (t₀ : ℝ) : Prop :=
  ∀ φ : M →ₗ[ℝ] ℝ, HasDerivAt (fun t => φ (f t)) (φ v) t₀

lemma WCont.map {f : X → M} (hf : WCont f) (L : M →ₗ[ℝ] M') : WCont fun t => L (f t) :=
  fun φ => hf (φ ∘ₗ L)

lemma WDeriv.map {f : ℝ → M} {v : M} {t₀ : ℝ} (hf : WDeriv f v t₀) (L : M →ₗ[ℝ] M') :
    WDeriv (fun t => L (f t)) (L v) t₀ := fun φ => hf (φ ∘ₗ L)

lemma WCont.const (z : M) : WCont fun _ : X => z := fun _ => continuous_const

variable [FiniteDimensional ℝ M]

private lemma expand (b : M →ₗ[ℝ] M' →ₗ[ℝ] M'') (φ : M'' →ₗ[ℝ] ℝ) (x : M) (y : M') :
    φ (b x y) = ∑ i, (Module.finBasis ℝ M).coord i x * φ (b (Module.finBasis ℝ M i) y) := by
  conv_lhs => rw [← (Module.finBasis ℝ M).sum_repr x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Basis.coord_apply]

lemma WCont.bilin {f : X → M} {g : X → M'} (hf : WCont f) (hg : WCont g)
    (b : M →ₗ[ℝ] M' →ₗ[ℝ] M'') : WCont fun t => b (f t) (g t) := fun φ => by
  rw [funext fun t => expand b φ (f t) (g t)]
  exact continuous_finsetSum _ fun i _ => (hf _).mul (hg (φ ∘ₗ b (Module.finBasis ℝ M i)))

lemma WCont.form {f : X → M} {g : X → M'} (hf : WCont f) (hg : WCont g)
    (b : M →ₗ[ℝ] M' →ₗ[ℝ] ℝ) : Continuous fun t => b (f t) (g t) :=
  hf.bilin hg b LinearMap.id

lemma WDeriv.bilin {f : ℝ → M} {g : ℝ → M'} {v : M} {v' : M'} {t₀ : ℝ} (hf : WDeriv f v t₀)
    (hg : WDeriv g v' t₀) (b : M →ₗ[ℝ] M' →ₗ[ℝ] M'') :
    WDeriv (fun t => b (f t) (g t)) (b v (g t₀) + b (f t₀) v') t₀ := fun φ => by
  rw [funext fun t => expand b φ (f t) (g t), map_add, expand b φ v, expand b φ (f t₀),
    ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hf _).mul (hg (φ ∘ₗ b (Module.finBasis ℝ M i)))

lemma WDeriv.form {f : ℝ → M} {g : ℝ → M'} {v : M} {v' : M'} {t₀ : ℝ} (hf : WDeriv f v t₀)
    (hg : WDeriv g v' t₀) (b : M →ₗ[ℝ] M' →ₗ[ℝ] ℝ) :
    HasDerivAt (fun t => b (f t) (g t)) (b v (g t₀) + b (f t₀) v') t₀ :=
  hf.bilin hg b LinearMap.id

omit [FiniteDimensional ℝ M] in
/-- The tangent space at `x` of a subset `S` of `M`: the velocities at `x` of the curves in `S`
through `x`. -/
def tangentAt (S : Set M) (x : M) : Set M :=
  {v | ∃ γ : ℝ → M, γ 0 = x ∧ (∀ t, γ t ∈ S) ∧ WDeriv γ v 0}

omit [FiniteDimensional ℝ M] in
/-- A linear map that preserves `S` and fixes `x` acts on the tangent space at `x`. -/
lemma tangentAt_map {S : Set M} {x v : M} (L : M →ₗ[ℝ] M) (hS : ∀ y ∈ S, L y ∈ S) (hx : L x = x)
    (hv : v ∈ tangentAt S x) : L v ∈ tangentAt S x := by
  obtain ⟨γ, h0, h1, h2⟩ := hv
  exact ⟨fun t => L (γ t), (congrArg L h0).trans hx, fun t => hS _ (h1 t), h2.map L⟩

end Weak

end

end Albert27
