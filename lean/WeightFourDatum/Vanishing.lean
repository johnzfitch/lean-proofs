/-
"The Weight-Four Datum", Theorem 7.3 (weight-four vanishing), first statement.

`F₄` is the group of algebra automorphisms of the Albert algebra. It acts on `V`, on `𝔣₄` by
conjugation and on `𝔣₄ ⊗ V`. The maps `𝒪`, `q` and `Δ` are equivariant. If `Y` is an equivariant map
from `𝔣₄ ⊗ V` to an `F₄`-module with `Y ∘ 𝒪 = 0`, then `Y = Y' ∘ q` for a unique `Y'`, which is
equivariant (`weight_four_vanishing`). The factorization itself does not need equivariance
(`exists_unique_factor`), since it follows from `im 𝒪 = ker q`.
-/
import WeightFourDatum.Cyclic
import Mathlib.RepresentationTheory.Intertwining

namespace WeightFourDatum

noncomputable section

open Albert LinearMap
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The group `F₄` of algebra automorphisms of the Albert algebra. -/
def F4 : Subgroup (Albert ≃ₗ[ℝ] Albert) where
  carrier := {g | ∀ x y, g (x * y) = g x * g y}
  mul_mem' {g h} hg hh x y := by
    rw [LinearEquiv.mul_apply, hh x y, hg]; rfl
  one_mem' _ _ := rfl
  inv_mem' {g} hg x y := by
    refine g.injective ?_
    rw [hg]
    have h : ∀ z, g (g⁻¹ z) = z := g.apply_symm_apply
    rw [h, h, h]

namespace F4

lemma map_mul (g : F4) (x y : Albert) : g.1 (x * y) = g.1 x * g.1 y := g.2 x y

lemma apply_inv (g : F4) (x : Albert) : g.1 ((g⁻¹).1 x) = x := g.1.apply_symm_apply x

lemma inv_apply (g : F4) (x : Albert) : (g⁻¹).1 (g.1 x) = x := g.1.symm_apply_apply x

/-- Automorphisms preserve the trace, since `9 tr x = tr L_x`. -/
lemma tr_map (g : F4) (x : Albert) : tr (g.1 x) = tr x := by
  have h : L (g.1 x) = g.1.conj (L x) := LinearMap.ext fun y => by
    rw [LinearEquiv.conj_apply_apply, L_apply, L_apply, map_mul]
    exact congrArg _ (g.1.apply_symm_apply y).symm
  have h1 := LinearMap.trace_conj' (L x) g.1
  rw [← h, trace_L, trace_L] at h1
  linarith

/-- Automorphisms preserve the trace form. -/
lemma inner_map (g : F4) (x y : Albert) : (inner ℝ (g.1 x) (g.1 y) : ℝ) = inner ℝ x y := by
  rw [inner_eq_tr, inner_eq_tr, ← map_mul, tr_map]

/-- The action of `F₄` on `V`. -/
def onV : Representation ℝ F4 V where
  toFun g := (g.1 : Albert →ₗ[ℝ] Albert).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    exact (tr_map g x).trans hx
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma coe_onV (g : F4) (c : V) : (onV g c : Albert) = g.1 c := rfl

/-- The action of `F₄` on `𝔣₄` by conjugation. -/
def onF : Representation ℝ F4 f4 where
  toFun g := ((g.1.conj : Module.End ℝ Albert →ₗ[ℝ] Module.End ℝ Albert).restrict
    (p := f4.toSubmodule) (q := f4.toSubmodule) fun X hX x y => by
      have h : ∀ z, g.1.conj X z = g.1 (X ((g⁻¹).1 z)) := fun z => rfl
      simp only [LinearEquiv.coe_coe, h]
      rw [map_mul, mem_f4.1 hX, map_add, map_mul, map_mul, apply_inv, apply_inv])
  map_one' := rfl
  map_mul' _ _ := rfl

lemma ev_onF (g : F4) (X : f4) (x : Albert) : ev (onF g X) x = g.1 (ev X ((g⁻¹).1 x)) := rfl

lemma ev_onF' (g : F4) (X : f4) (x : Albert) : ev (onF g X) (g.1 x) = g.1 (ev X x) := by
  rw [ev_onF, inv_apply]

/-- The action of `F₄` on `𝔣₄ ⊗ V`. -/
def onT : Representation ℝ F4 T := onF.tprod onV

@[simp] lemma onT_tmul (g : F4) (X : f4) (c : V) :
    onT g (X ⊗ₜ[ℝ] c) = onF g X ⊗ₜ[ℝ] onV g c := rfl

lemma onF_dd (g : F4) (a b : Albert) : onF g (dd a b) = dd (g.1 a) (g.1 b) := by
  refine ev_injective (LinearMap.ext fun x => ?_)
  rw [ev_onF, ev_dd_apply, ev_dd_apply, map_sub, map_mul, map_mul, map_mul, map_mul, apply_inv]

end F4

/-- `𝒪` is equivariant. -/
theorem F4.onT_Ob (g : F4) (a b c : V) : onT g (Ob a b c) = Ob (onV g a) (onV g b) (onV g c) := by
  simp only [Ob, map_add, onT_tmul, onF_dd, coe_onV]

namespace F4

/-- `q` is equivariant. -/
def qMap : onT.IntertwiningMap onV where
  toLinearMap := q
  isIntertwining' g := TensorProduct.ext' fun X c => Subtype.ext (ev_onF' g X c)

lemma q_onT (g : F4) (t : T) : q (onT g t) = onV g (q t) :=
  LinearMap.congr_fun (qMap.isIntertwining' g) t

lemma inner_onF (g : F4) (X Y : f4) : (inner ℝ (onF g X) (onF g Y) : ℝ) = inner ℝ X Y := by
  rw [inner_f4, inner_f4]
  have h2 : ev (onF g X) * ev (onF g Y) = g.1.conj (ev X * ev Y) := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearEquiv.conj_comp]; rfl
  rw [h2, LinearMap.trace_conj']

end F4

/-- The cross operator is equivariant. -/
theorem F4.cross_onT (g : F4) (t : T) : cross (onT g t) = onT g (cross t) := by
  have h : ∀ (X Y : f4) (d u : V), (inner ℝ (onT g (X ⊗ₜ[ℝ] d)) (onT g (Y ⊗ₜ[ℝ] u)) : ℝ) =
      inner ℝ (X ⊗ₜ[ℝ] d) (Y ⊗ₜ[ℝ] u) := fun X Y d u => by
    rw [onT_tmul, onT_tmul, TensorProduct.inner_tmul, TensorProduct.inner_tmul, inner_onF]
    exact congrArg _ (inner_map g d u)
  have h' : ∀ s t : T, (inner ℝ (onT g s) (onT g t) : ℝ) = inner ℝ s t := fun s t => by
    have h1 : LinearMap.adjoint (onT g) ∘ₗ onT g = LinearMap.id := ext_T fun X Y d u => by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, h]; rfl
    rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, h1, LinearMap.id_apply]
  have hinv : ∀ t : T, onT g (onT g⁻¹ t) = t := fun t => by
    rw [← Module.End.mul_apply, ← _root_.map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  suffices H : cross ∘ₗ onT g = onT g ∘ₗ cross from LinearMap.congr_fun H t
  refine ext_T fun X Y d u => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hinv (Y ⊗ₜ[ℝ] u), h', onT_tmul, onT_tmul,
    onT_tmul, inner_cross, inner_cross]
  simp only [coe_onV]
  rw [ev_onF', ev_onF', ev_onF', ev_onF', inner_map, inner_map]

/-! ### Theorem 7.3 -/

/-- Theorem 7.3 without equivariance: a linear map `Y` on `𝔣₄ ⊗ V` with
`Y(D_{a,b} ⊗ c) + Y(D_{b,c} ⊗ a) + Y(D_{c,a} ⊗ b) = 0` is `Y' ∘ q` for a unique linear `Y'`. -/
theorem exists_unique_factor {M : Type*} [AddCommGroup M] [Module ℝ M] (Y : T →ₗ[ℝ] M)
    (hY : ∀ a b c : V, Y (dd (a : Albert) b ⊗ₜ[ℝ] c) + Y (dd (b : Albert) c ⊗ₜ[ℝ] a) +
      Y (dd (c : Albert) a ⊗ₜ[ℝ] b) = 0) : ∃! Y' : V →ₗ[ℝ] M, Y = Y' ∘ₗ q := by
  have h : LinearMap.ker q ≤ LinearMap.ker Y := by
    rw [← range_ObL]
    rintro _ ⟨x, rfl⟩
    have h1 : Y ∘ₗ ObL = 0 := wedge_ext fun a b c => by
      rw [LinearMap.comp_apply, ObL_wedge, Ob, map_add, map_add, hY, LinearMap.zero_apply]
    exact LinearMap.congr_fun h1 x
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 q_surjective)
  refine ⟨Y ∘ₗ s, LinearMap.ext fun t => ?_, fun Y' h' => ?_⟩
  · have h2 : s (q t) - t ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
    have h3 := LinearMap.mem_ker.1 (h h2)
    rw [map_sub, sub_eq_zero] at h3
    exact h3.symm
  · rw [h', LinearMap.comp_assoc, hs, LinearMap.comp_id]

/-- Theorem 7.3: let `M` be an `F₄`-module and `Y : 𝔣₄ ⊗ V → M` an equivariant map with
`Y(D_{a,b} ⊗ c) + Y(D_{b,c} ⊗ a) + Y(D_{c,a} ⊗ b) = 0` for all `a, b, c` in `V`. Then `Y` is zero on
`273 ⊕ 1053`, and `Y = Y' ∘ q` for a unique equivariant `Y' : V → M`. -/
theorem weight_four_vanishing {M : Type*} [AddCommGroup M] [Module ℝ M]
    (ρ : Representation ℝ F4 M) (Y : F4.onT.IntertwiningMap ρ)
    (hY : ∀ a b c : V, Y (dd (a : Albert) b ⊗ₜ[ℝ] c) + Y (dd (b : Albert) c ⊗ₜ[ℝ] a) +
      Y (dd (c : Albert) a ⊗ₜ[ℝ] b) = 0) :
    (∀ t ∈ Ch273 ⊔ Ch1053, Y t = 0) ∧
      ∃! Y' : F4.onV.IntertwiningMap ρ, ∀ t, Y t = Y' (q t) := by
  obtain ⟨Z, hZ, hZ'⟩ := exists_unique_factor Y.toLinearMap hY
  have hZ1 : ∀ t, Y t = Z (q t) := fun t => LinearMap.congr_fun hZ t
  refine ⟨fun t ht => ?_, ⟨⟨Z, fun g => ?_⟩, hZ1, fun Y' h' => ?_⟩⟩
  · rw [← ker_q, LinearMap.mem_ker] at ht
    rw [hZ1, ht, map_zero]
  · refine LinearMap.ext fun v => ?_
    obtain ⟨t, rfl⟩ := q_surjective v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← F4.q_onT, ← hZ1, ← hZ1]
    exact LinearMap.congr_fun (Y.isIntertwining' g) t
  · have h1 := hZ' Y'.toLinearMap (LinearMap.ext fun t => h' t)
    cases Y'
    simp only [Representation.IntertwiningMap.mk.injEq]
    exact h1

end

end WeightFourDatum
