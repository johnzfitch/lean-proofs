/-
"The Shadow Line", Definition 6.1 and Proposition 6.1, equation (10): the symmetric space
`E₆₍₋₂₆₎/F₄` is the set `{x > 0, N(x) = 1}` in `J₃(𝕆)`.

`Str` is the group of the linear maps that preserve the cubic norm. The library `TripleCoincidence`
has the bijection of `Str / F₄` with the slice (`cosetEquiv`). Here:

* `Str` is connected (`isConnected_Str`), so it is the group `G_𝕆` of Definition 6.1,
* the group form of the Cartan involution, `g ↦ (gᵀ)⁻¹`, has the fixed group `F₄`
  (`contra_eq_self`),
* the bijection is a homeomorphism (`coset_homeomorph`) and commutes with the action of `Str`,
* the metric `⟨P(x⁻¹)u, v⟩` on the slice is positive definite and invariant (`gmet_invariant`), and
  `x ↦ x⁻¹` is an isometry with the only fixed point `1` and the derivative `-1` there
  (`geodesic_symmetry`),
* the slice has dimension 26 and is not compact (`finrank_tangent`, `slice_not_compact`), while the
  orbit `F₄/Spin(9)` of a primitive idempotent is compact of dimension 16 (`plane_dim`).

Every `g` in `Str` is `P(y) k` with `y > 0`, `N(y) = 1` and `k` in `F₄` (`polar`).
-/
import AlbertPairChannels.AnalyticPolar
import AlbertPairChannels.Words
import TripleCoincidence.Homomorphisms
import TripleCoincidence.SymmetricSpace

namespace ShadowLine

open AlbertPairChannels hiding Str polar
open AlbertPairChannels.J TripleCoincidence Topology
open RotationSeparation (Oct)
open Module (finrank)
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The slice and the polar decomposition -/

/-- The norm-one slice `{x > 0, N(x) = 1}` of the cone. -/
def slice : Set J := {x | x ∈ Om ∧ nrm x = 1}

lemma one_mem_slice : (1 : J) ∈ slice := ⟨one_mem_Om, nrm_one⟩

lemma invJ_slice {x : J} (hx : x ∈ slice) : invJ x = sharp x := by
  rw [invJ, hx.2, inv_one, one_smul]

lemma sharp_mem_slice {x : J} (hx : x ∈ slice) : sharp x ∈ slice := by
  rw [← invJ_slice hx]
  exact ⟨invJ_mem hx.1, by rw [nrm_invJ hx.1, hx.2, inv_one]⟩

lemma sharp_sharp_slice {x : J} (hx : x ∈ slice) : sharp (sharp x) = x := by
  rw [sharp_sharp, hx.2, one_smul]

lemma sqrtJ_mem_slice {x : J} (hx : x ∈ slice) : sqrtJ x ∈ slice := by
  have h0 := nrm_pos (sqrtJ_mem hx.1)
  have h3 := nrm_P (sqrtJ x) 1
  rw [P_sqrtJ_one hx.1, hx.2, nrm_one, mul_one] at h3
  exact ⟨sqrtJ_mem hx.1, by nlinarith⟩

/-- The operator `P(y)` for `y` in the slice, as an element of `Str`. -/
noncomputable def PStr {y : J} (hy : y ∈ slice) : Str :=
  ⟨LinearEquiv.ofLinearMap (P y) (P (invJ y)) (P_mul_invJ (nrm_pos hy.1).ne')
    (P_invJ_mul (nrm_pos hy.1).ne'), fun z => by
      change nrm (P y z) = nrm z
      rw [nrm_P, hy.2, one_pow, one_mul]⟩

lemma PStr_apply {y : J} (hy : y ∈ slice) (z : J) : (PStr hy).1 z = P y z := rfl

/-- The polar decomposition of `Str`: `g = P(y) k` with `y > 0`, `N(y) = 1` and `k` in `F₄`. -/
theorem polar (g : Str) : ∃ (y : J) (hy : y ∈ slice) (k : F4), ∀ x, g.1 x = (PStr hy).1 (k x) := by
  have hx : g.1 1 ∈ slice := (one_orbit _).1 ⟨g.1, g.2, rfl⟩
  have hy := sqrtJ_mem_slice hx
  have hk : (PStr hy)⁻¹.1 (g.1 1) = 1 := by
    change (PStr hy).1.symm (g.1 1) = 1
    rw [LinearEquiv.symm_apply_eq, PStr_apply, P_sqrtJ_one hx.1]
  refine ⟨_, hy, ⟨((PStr hy)⁻¹ * g).1, stab_one.1 ⟨((PStr hy)⁻¹ * g).2, hk⟩⟩, fun x => ?_⟩
  exact ((PStr hy).1.apply_symm_apply (g.1 x)).symm

/-! ### The involution of the group -/

/-- `g ↦ (gᵀ)⁻¹` on the invertible linear maps. -/
noncomputable def contra (g : J ≃ₗ[ℝ] J) : J ≃ₗ[ℝ] J :=
  LinearEquiv.ofLinearMap (LinearMap.adjoint g.symm.toLinearMap)
    (LinearMap.adjoint g.toLinearMap)
    (by rw [← LinearMap.adjoint_comp, LinearEquiv.comp_symm, LinearMap.adjoint_id])
    (by rw [← LinearMap.adjoint_comp, LinearEquiv.symm_comp, LinearMap.adjoint_id])

lemma inner_contra (g : J ≃ₗ[ℝ] J) (x y : J) : ⟪contra g x, g y⟫ = ⟪x, y⟫ := by
  change ⟪LinearMap.adjoint g.symm.toLinearMap x, g y⟫ = _
  rw [LinearMap.adjoint_inner_left]; simp

lemma contra_unique {g h : J ≃ₗ[ℝ] J} (H : ∀ x y, ⟪h x, g y⟫ = ⟪x, y⟫) : contra g = h :=
  LinearEquiv.ext fun x => ext_inner_right ℝ fun z => by
    obtain ⟨y, rfl⟩ := g.surjective z
    rw [inner_contra, H]

lemma contra_contra (g : J ≃ₗ[ℝ] J) : contra (contra g) = g :=
  contra_unique fun x y => by rw [real_inner_comm, inner_contra, real_inner_comm]

lemma contra_mul (g h : J ≃ₗ[ℝ] J) : contra (g * h) = contra g * contra h :=
  contra_unique fun x y => by
    change ⟪contra g (contra h x), g (h y)⟫ = _
    rw [inner_contra, inner_contra]

lemma contra_mem {g : J ≃ₗ[ℝ] J} (hg : g ∈ Str) : contra g ∈ Str := by
  obtain ⟨y, hy, k, h⟩ := polar ⟨g, hg⟩
  have h1 : contra g = ((PStr hy)⁻¹ * ⟨k.1, F4_le_Str k.2⟩ : Str).1 := by
    refine contra_unique fun x z => ?_
    change ⟪(PStr hy).1.symm (k x), g z⟫ = _
    rw [show g z = (PStr hy).1 (k z) from h z, PStr_apply, ← inner_P, ← PStr_apply hy,
      LinearEquiv.apply_symm_apply, F4.inner_map]
  rw [h1]; exact ((PStr hy)⁻¹ * _ : Str).2

/-- The Cartan involution of the group, `g ↦ (gᵀ)⁻¹`. Its derivative at the identity is
`A ↦ -Aᵀ`. -/
noncomputable def groupInv : Str →* Str where
  toFun g := ⟨contra g.1, contra_mem g.2⟩
  map_one' := Subtype.ext (contra_unique fun _ _ => rfl)
  map_mul' g h := Subtype.ext (contra_mul g.1 h.1)

/-- For `g` in `Str` one has `(g x)# = (gᵀ)⁻¹ x#`. -/
lemma sharp_str {g : J ≃ₗ[ℝ] J} (hg : g ∈ Str) (x : J) : sharp (g x) = contra g (sharp x) := by
  refine ext_inner_right ℝ fun z => ?_
  obtain ⟨y, rfl⟩ := g.surjective z
  rw [inner_contra]
  have h1 := (hasFDerivAt_nrm (g x)).comp x
    (LinearMap.toContinuousLinearMap g.toLinearMap).hasFDerivAt
  have h2 : (fun x : J => nrm x) ∘ (LinearMap.toContinuousLinearMap g.toLinearMap : J → J) =
      fun x => nrm x := funext fun x => hg x
  have h1 : HasFDerivAt (fun x : J => nrm x) _ x := h2 ▸ h1
  exact congrArg (fun T : J →L[ℝ] ℝ => T y) (h1.unique (hasFDerivAt_nrm x))

/-- The only fixed point of `x ↦ x#` in the slice is the unit. -/
lemma sharp_eq_self {x : J} (hx : x ∈ slice) : sharp x = x ↔ x = 1 := by
  constructor
  · intro h
    have h1 : x * x = 1 := by
      have h2 := sharp_mul_self x
      rwa [h, hx.2, one_smul] at h2
    exact (sqrtJ_unique hx.1 h1).symm.trans (sqrtJ_unique one_mem_Om (one_mul 1))
  · rintro rfl; exact sharp_one

/-- **Definition 6.1**: the fixed group of the Cartan involution `g ↦ (gᵀ)⁻¹` of `Str` is `F₄`. So
`F₄` is the subgroup of the orthogonal maps in `Str`. -/
theorem contra_eq_self (g : Str) : groupInv g = g ↔ g.1 ∈ F4 := by
  constructor
  · intro h
    have h1 : contra g.1 = g.1 := congrArg Subtype.val h
    refine stab_one.1 ⟨g.2, (sharp_eq_self ((one_orbit _).1 ⟨g.1, g.2, rfl⟩)).1 ?_⟩
    rw [sharp_str g.2, h1, sharp_one]
  · intro h
    exact Subtype.ext (contra_unique fun x y => F4.inner_map ⟨g.1, h⟩ x y)

/-! ### The invariant metric and the symmetries -/

/-- For `h` in `Str` one has `P(h z) = h P(z) hᵀ`. -/
lemma P_str {h : J ≃ₗ[ℝ] J} (hh : h ∈ Str) (z u : J) : P (h z) (contra h u) = h (P z u) := by
  have h1 : ∀ a b, cross (contra h a) (contra h b) = h (cross a b) := fun a b => by
    have h2 : ∀ a, sharp (contra h a) = h (sharp a) := fun a => by
      rw [sharp_str (contra_mem hh), contra_contra]
    rw [cross, cross, ← map_add, h2, h2, h2, map_sub, map_sub]
  rw [P_eq, P_eq, sharp_str hh, h1, map_sub, map_smul, real_inner_comm, inner_contra,
    real_inner_comm]

/-- The Riemannian metric of the slice at the point `x`: `⟨P(x⁻¹)u, v⟩`. At `x = 1` it is the trace
form. -/
noncomputable def gmet (x u v : J) : ℝ := ⟪P (invJ x) u, v⟫

/-- The tangent space of the slice at `x`, the kernel of the derivative of the norm. -/
noncomputable def tangent (x : J) : Submodule ℝ J := LinearMap.ker (innerSL ℝ (sharp x)).toLinearMap

lemma mem_tangent {x u : J} : u ∈ tangent x ↔ ⟪sharp x, u⟫ = 0 := LinearMap.mem_ker

/-- The tangent space of the slice at the unit is `J₀`. -/
lemma tangent_one : tangent 1 = V := by
  ext u; rw [mem_tangent, sharp_one, inner_one_left, mem_V]

/-- **Proposition 6.1**: the group `Str` acts transitively on the slice, the metric `gmet` is
positive definite, and `Str` preserves it. -/
theorem gmet_invariant :
    (∀ x ∈ slice, ∀ y ∈ slice, ∃ g : Str, g.1 x = y) ∧
    (∀ x ∈ slice, ∀ u, u ≠ 0 → 0 < gmet x u u) ∧
    ∀ g : Str, ∀ x ∈ slice, g.1 x ∈ slice ∧ (∀ u, u ∈ tangent x ↔ g.1 u ∈ tangent (g.1 x)) ∧
      ∀ u v, gmet (g.1 x) (g.1 u) (g.1 v) = gmet x u v := by
  have h0 : ∀ g : Str, ∀ x ∈ slice, g.1 x ∈ slice := fun g x hx => by
    obtain ⟨h, hh, rfl⟩ := (one_orbit x).2 hx
    exact (one_orbit _).1 ⟨g.1 * h, Str.mul_mem g.2 hh, rfl⟩
  refine ⟨fun x hx y hy => ?_, fun x hx u hu => P_posDef (invJ_mem hx.1) hu,
    fun g x hx => ⟨h0 g x hx, fun u => ?_, fun u v => ?_⟩⟩
  · obtain ⟨g, hg, rfl⟩ := (one_orbit x).2 hx
    obtain ⟨h, hh, rfl⟩ := (one_orbit y).2 hy
    exact ⟨⟨h * g⁻¹, Str.mul_mem hh (Str.inv_mem hg)⟩, congrArg h (g.symm_apply_apply 1)⟩
  · rw [mem_tangent, mem_tangent, sharp_str g.2, inner_contra]
  · rw [gmet, invJ_slice (h0 g x hx), sharp_str g.2, gmet, invJ_slice hx]
    have h1 := P_str (contra_mem g.2) (sharp x) u
    rw [contra_contra] at h1
    rw [h1, inner_contra]

/-- On tangent vectors of the slice the derivative of `x ↦ x#` is `-P(x⁻¹)`. -/
lemma cross_tangent {x u : J} (hx : x ∈ slice) (hu : u ∈ tangent x) :
    cross x u = -P (sharp x) u := by
  rw [P_eq, mem_tangent.1 hu, zero_smul, zero_sub, neg_neg, sharp_sharp_slice hx]

/-- **Proposition 6.1**: the slice is a symmetric space. The map `x ↦ x⁻¹ = x#` of the slice to
itself is an involution; its derivative at `x` is `u ↦ x × u`, which preserves the metric, and which
is `-1` at `x = 1`; its only fixed point is `1`; and it turns the action of `g` into the action of
`(gᵀ)⁻¹`. -/
theorem geodesic_symmetry :
    (∀ x ∈ slice, sharp x ∈ slice ∧ sharp (sharp x) = x ∧ (sharp x = x ↔ x = 1)) ∧
    (∀ x, HasFDerivAt sharp (crossC x) x) ∧
    (∀ x ∈ slice, ∀ u ∈ tangent x, ∀ v ∈ tangent x,
      cross x u ∈ tangent (sharp x) ∧ gmet (sharp x) (cross x u) (cross x v) = gmet x u v) ∧
    (∀ u ∈ tangent 1, cross 1 u = -u) ∧
    ∀ (g : Str) (x : J), sharp (g.1 x) = (groupInv g).1 (sharp x) := by
  refine ⟨fun x hx => ⟨sharp_mem_slice hx, sharp_sharp_slice hx, sharp_eq_self hx⟩, fun x => ?_,
    fun x hx u hu v hv => ⟨?_, ?_⟩, fun u hu => ?_, fun g x => sharp_str g.2 x⟩
  · simpa using hd_sharp (hasFDerivAt_id x)
  · rw [mem_tangent, sharp_sharp_slice hx, cross_tangent hx hu, inner_neg_right, ← inner_P,
      ← invJ_slice hx]
    have h1 : P (invJ x) x = sharp x := by
      rw [invJ_slice hx, P_eq, sharp_sharp_slice hx, cross_self, inner_sharp_self,
        hx.2]
      module
    rw [h1, mem_tangent.1 hu, neg_zero]
  · have h1 : ∀ w, P x (P (sharp x) w) = w := fun w => by
      have h2 := congrArg (fun T : Module.End ℝ J => T w) (P_mul_invJ (nrm_pos hx.1).ne')
      rwa [invJ_slice hx] at h2
    rw [gmet, gmet, invJ_slice (sharp_mem_slice hx), sharp_sharp_slice hx, cross_tangent hx hu,
      cross_tangent hx hv, map_neg, inner_neg_left, inner_neg_right, neg_neg, h1, invJ_slice hx,
      ← inner_P]
  · rw [cross_tangent one_mem_slice hu, sharp_one, P_one]; rfl

/-! ### Dimension, topology -/

/-- **Proposition 6.1**: the slice has dimension 26. At each point the derivative of the norm is not
zero, and its kernel has dimension 26. -/
theorem finrank_tangent {x : J} (hx : x ∈ slice) : finrank ℝ (tangent x) = 26 := by
  obtain ⟨g, hg, rfl⟩ := (one_orbit x).2 hx
  have h1 : tangent (g 1) = V.map g.toLinearMap := by
    ext u
    rw [← tangent_one, Submodule.mem_map]
    constructor
    · intro hu
      refine ⟨g.symm u, ((gmet_invariant.2.2 ⟨g, hg⟩ 1 one_mem_slice).2.1 _).2 ?_,
        g.apply_symm_apply u⟩
      change g (g.symm u) ∈ _
      rwa [g.apply_symm_apply]
    · rintro ⟨w, hw, rfl⟩
      exact ((gmet_invariant.2.2 ⟨g, hg⟩ 1 one_mem_slice).2.1 _).1 hw
  rw [h1]
  exact (LinearEquiv.finrank_map_eq g V).trans AlbertPairChannels.finrank_V

lemma continuous_nrm : Continuous fun x : J => nrm x :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_nrm x).continuousAt

/-- **Proposition 6.1**: the slice is not compact. -/
theorem slice_not_compact : ¬ IsCompact slice := fun h => by
  obtain ⟨C, hC⟩ := h.exists_bound_of_continuousOn (f := dgL 0)
    (LinearMap.continuous_of_finiteDimensional _).continuousOn
  have h0 : 0 < |C| + 1 := by positivity
  have h1 : diag ![|C| + 1, (|C| + 1)⁻¹, 1] ∈ slice := by
    refine ⟨diag_mem_Om.2 (Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2
      ⟨inv_pos.2 h0, one_pos⟩⟩), ?_⟩
    rw [nrm_diag, Fin.prod_univ_three]
    change (|C| + 1) * (|C| + 1)⁻¹ * 1 = 1
    rw [mul_inv_cancel₀ h0.ne', one_mul]
  have h2 := hC _ h1
  rw [dgL_apply, dg_diag] at h2
  change ‖|C| + 1‖ ≤ C at h2
  rw [Real.norm_of_nonneg h0.le] at h2
  linarith [le_abs_self C]

/-- The slice is connected. -/
lemma isConnected_slice : IsConnected slice := by
  have h1 : IsConnected Om := by
    refine Convex.isConnected (fun x hx y hy a b ha hb hab => ?_) ⟨1, one_mem_Om⟩
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab; rw [zero_smul, zero_add, hab, one_smul]; exact hy
    rcases hb.eq_or_lt with rfl | hb
    · rw [add_zero] at hab; rw [zero_smul, add_zero, hab, one_smul]; exact hx
    · exact add_mem_Om (smul_mem_Om hx ha) (smul_mem_Om hy hb)
  have h2 : slice = (fun x : J => (nrm x ^ (-(1 / 3) : ℝ)) • x) '' Om := by
    ext x
    constructor
    · intro hx
      exact ⟨x, hx.1, by change nrm x ^ _ • x = x; rw [hx.2, Real.one_rpow, one_smul]⟩
    · rintro ⟨y, hy, rfl⟩
      have h3 := nrm_pos hy
      refine ⟨smul_mem_Om hy (Real.rpow_pos_of_pos h3 _), ?_⟩
      rw [nrm_smul, ← Real.rpow_natCast, ← Real.rpow_mul h3.le]
      norm_num
      rw [Real.rpow_neg_one, inv_mul_cancel₀ h3.ne']
  rw [h2]
  exact h1.image _ ((continuous_nrm.continuousOn.rpow_const fun x hx =>
    .inl (nrm_pos hx).ne').smul continuousOn_id)

/-- The topology of `Str` as a group of operators on `J`. -/
noncomputable instance topStr : TopologicalSpace Str :=
  .induced (fun g => toC g.1.toLinearMap) inferInstance

lemma continuous_Str_iff {X : Type*} [TopologicalSpace X] {f : X → Str} :
    Continuous f ↔ ∀ x, Continuous fun t => (f t).1 x := by
  rw [(⟨rfl⟩ : IsInducing fun g : Str => toC g.1.toLinearMap).continuous_iff, continuous_clm_apply]
  rfl

lemma continuous_PStr {X : Type*} [TopologicalSpace X] {f : X → J} (h : Continuous f)
    (hf : ∀ x, f x ∈ slice) : Continuous fun x => PStr (hf x) := by
  refine continuous_Str_iff.2 fun z => ?_
  change Continuous fun x => (2 : ℝ) • (f x * (f x * z)) - f x * f x * z
  exact ((h.mul (h.mul continuous_const)).const_smul (2 : ℝ)).sub ((h.mul h).mul continuous_const)

/-- **Definition 6.1**: the group `Str` of the linear maps that preserve the cubic norm of `J₃(𝕆)`
is connected, so it is its own identity component. -/
theorem isConnected_Str : ConnectedSpace Str := by
  have h0 : ConnectedSpace slice := isConnected_iff_connectedSpace.1 isConnected_slice
  have h1 : Continuous fun p : slice × F4 => PStr p.1.2 * ⟨p.2.1, F4_le_Str p.2.2⟩ := by
    refine continuous_Str_iff.2 fun z => ?_
    change Continuous fun p : slice × F4 =>
      (2 : ℝ) • ((p.1 : J) * (p.1 * p.2 z)) - (p.1 : J) * p.1 * p.2 z
    have h := (continuous_subtype_val (p := fun y : J => y ∈ slice)).comp
      (continuous_fst (X := slice) (Y := F4))
    have h2 : Continuous fun p : slice × F4 => p.2 z :=
      (continuous_F4_iff.1 continuous_id z).comp continuous_snd
    exact ((h.mul (h.mul h2)).const_smul (2 : ℝ)).sub ((h.mul h).mul h2)
  refine Function.Surjective.connectedSpace (fun g => ?_) h1
  obtain ⟨y, hy, k, h⟩ := polar g
  exact ⟨(⟨y, hy⟩, k), Subtype.ext (LinearEquiv.ext fun x => (h x).symm)⟩

/-- **Proposition 6.1**, equation (10): `E₆₍₋₂₆₎/F₄ ≅ {x > 0, N(x) = 1}`. The map `g F₄ ↦ g 1` is a
homeomorphism of the coset space with the slice. It commutes with the action of `Str`. -/
theorem coset_homeomorph : ∃ Φ : (Str ⧸ F4.subgroupOf Str) ≃ₜ slice,
    (∀ g : Str, (Φ (QuotientGroup.mk g) : J) = g.1 1) ∧
      ∀ (g : Str) (c : Str ⧸ F4.subgroupOf Str), (Φ (g • c) : J) = g.1 (Φ c) := by
  have hc : Continuous fun x : slice => sqrtJ (x : J) := continuous_iff_continuousAt.2 fun x =>
    (sqrtJ_analyticAt x.2.1).continuousAt.comp continuous_subtype_val.continuousAt
  let e : (Str ⧸ F4.subgroupOf Str) ≃ slice :=
    cosetEquiv.trans (Equiv.subtypeEquivRight fun x => Iff.rfl)
  have he : ∀ g : Str, (e (QuotientGroup.mk g) : J) = g.1 1 := fun g => rfl
  have hs : ∀ x : slice, e.symm x = QuotientGroup.mk (PStr (sqrtJ_mem_slice x.2)) := fun x => by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (by rw [he, PStr_apply, P_sqrtJ_one x.2.1])
  have h1 : Continuous e := by
    refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (Continuous.subtype_mk ?_ _)
    exact continuous_Str_iff.1 continuous_id 1
  have h2 : Continuous e.symm := by
    rw [show (e.symm : slice → _) = _ from funext hs]
    exact QuotientGroup.continuous_mk.comp (continuous_PStr hc fun x => sqrtJ_mem_slice x.2)
  refine ⟨⟨e, h1, h2⟩, he, fun g c => ?_⟩
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective c
  rfl

/-- **Proposition 6.1**, the comparison with the Cayley plane `F₄/Spin(9)`, the orbit of a primitive
idempotent `p` under `F₄`: it is compact, and its tangent space `{D p : D ∈ Der(J)}` at `p` has
dimension 16. The slice is not compact and has dimension 26. -/
theorem plane_dim {p : J} (hp : IsPrimitive p) : IsCompact (Set.range fun g : F4 => g p) ∧
    finrank ℝ (LinearMap.range ((LinearMap.applyₗ p) ∘ₗ DerJ.toSubmodule.subtype)) = 16 := by
  refine ⟨isCompact_range (continuous_F4_iff.1 continuous_id p), ?_⟩
  have key : LinearMap.range ((LinearMap.applyₗ p) ∘ₗ DerJ.toSubmodule.subtype) =
      peirceSpace ℝ p (2⁻¹ : ℝ) := by
    ext u
    rw [LinearMap.mem_range, mem_peirceSpace]
    constructor
    · rintro ⟨D, rfl⟩
      have h1 := D.2 p p
      change p * D.1 p = (2⁻¹ : ℝ) • D.1 p
      rw [hp.1, mul_comm (D.1 p), ← two_smul ℝ] at h1
      calc p * D.1 p = (2⁻¹ : ℝ) • (2 : ℝ) • (p * D.1 p) := by rw [smul_smul]; norm_num
        _ = _ := by rw [← h1]
    · intro hu
      refine ⟨⟨(-4 : ℝ) • br p u, DerJ.smul_mem _ (br_mem_DerJ p u)⟩, ?_⟩
      change (-4 : ℝ) • br p u p = u
      rw [br_apply, hp.1, mul_comm u p, hu, mul_smul_comm, hu]
      module
  rw [key]
  exact (peirce_dims hp).2.2.1

end ShadowLine
