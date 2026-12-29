/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 4.14 (2) and (3): the automorphisms of `J` that fix a primitive idempotent `p`, and the
automorphisms of the algebra `J₁(c) = J₀(p)`, `c = e - p`.

Let `W` be the space of the traceless elements of `J₀(p)`, of dimension nine. For `u` in `W` with
`u² = e - p` the element `s = p + u` has the square `e`, and `P(s)` is an automorphism that fixes
`p`; on `W` it is the negative of the reflection in `u^⊥`, and on `J_{1/2}(p)` it is the Clifford
operator `2 L_u`. By the theorem of Cartan and Dieudonné the products of an even number of these
elements act on `W` as all rotations. An automorphism that fixes `p` and is `1` on `W` commutes with
the Clifford operators, so it is `1` or the sign change `z` of the half-space; none is `-1` on `W`.
Hence the stabilizer of `p` is a double covering of `SO(9)` with the kernel `{1, z}`, which is its
center. The connectedness and the final statements are in `FaceSpin.lean`.
-/
import AlbertPairChannels.FaceStab
import AlbertPairChannels.RotationGroup
import Mathlib.LinearAlgebra.Center

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

variable {p x y z u v w s : J}

/-! ### Symmetries -/

lemma P_sq (hs : s * s = 1) (x : J) : P s (P s x) = x := by
  have h := congrArg (fun T : J →ₗ[ℝ] J => T x) (fundamental s 1)
  rw [P_apply_one, hs] at h
  have h1 : ∀ y, P (1 : J) y = y := fun y => by
    rw [P_apply, one_mul, one_mul, mul_one, one_mul]; module
  rw [h1] at h
  have h2 : x = P s (P 1 (P s x)) := h
  rw [h1] at h2
  exact h2.symm

/-- `P(s)` is an automorphism if `s² = e`. -/
noncomputable def sym (s : J) (hs : s * s = 1) : F4 := F4.mk (P s) (P s) (P_sq hs) (P_sq hs)
  fun x y => by
    have h1 : ∀ x, P s (x * x) = P s x * P s x := fun x => by
      have h := congrArg (fun T : J →ₗ[ℝ] J => T 1) (fundamental s x)
      have h2 : P (P s x) 1 = P s (P x (P s 1)) := h
      rw [P_apply_one, P_apply_one, hs, P_apply_one] at h2
      exact h2.symm
    have e : ∀ a b : J, a * b = (1 / 4 : ℝ) • ((a + b) * (a + b) - (a - b) * (a - b)) :=
      fun a b => by
        simp only [add_mul, mul_add, sub_mul, mul_sub, mul_comm b a]; module
    rw [e x y, map_smul, map_sub, h1, h1, map_add, map_sub, ← e]

@[simp] lemma sym_apply (hs : s * s = 1) (x : J) : sym s hs x = P s x := rfl

lemma add_sq (hp : IsPrimitive p) (hu : u ∈ W0 p) (h2 : ⟪u, u⟫ = 2) :
    (p + u) * (p + u) = 1 := by
  have h := (mem_W0.1 hu).1
  rw [add_mul, mul_add, mul_add, hp.1, h, mul_comm u p, h, W0_mul hp hu hu, h2]
  module

lemma P_add_p (hp : IsPrimitive p) (hu : u ∈ W0 p) (h2 : ⟪u, u⟫ = 2) : P (p + u) p = p := by
  have h : (p + u) * p = p := by
    rw [add_mul, hp.1, mul_comm u p, (mem_W0.1 hu).1, add_zero]
  rw [P_apply, add_sq hp hu h2, h, h, one_mul]; module

/-- On `W` the symmetry `P(p + u)` is the negative of the reflection in `u^⊥`. -/
lemma P_add_W0 (hp : IsPrimitive p) (hu : u ∈ W0 p) (h2 : ⟪u, u⟫ = 2) (hw : w ∈ W0 p) :
    P (p + u) w = ⟪u, w⟫ • u - w := by
  have h1 : (p + u) * w = (⟪u, w⟫ / 2) • (1 - p) := by
    rw [add_mul, (mem_W0.1 hw).1, zero_add, W0_mul hp hu hw]
  have h3 : (p + u) * (1 - p) = u := by
    rw [add_mul, mem_J0.1 (compl_mem hp), zero_add, mul_comm, compl_mul hu.1]
  rw [P_apply, add_sq hp hu h2, h1, mul_smul_comm, h3, one_mul]; module

/-- On the half-space the symmetry `P(p + u)` is the Clifford operator `2 L_u`. -/
lemma P_add_Jh (hp : IsPrimitive p) (hu : u ∈ W0 p) (h2 : ⟪u, u⟫ = 2) (hz : z ∈ Jh p) :
    P (p + u) z = (2 : ℝ) • (u * z) := by
  have h1 : ∀ z ∈ Jh p, (p + u) * z = (1 / 2 : ℝ) • z + u * z := fun z hz => by
    rw [add_mul, mem_Jh.1 hz]
  rw [P_apply, add_sq hp hu h2, h1 z hz, mul_add, mul_smul_comm, h1 z hz,
    h1 _ (J0_mul_Jh hp hu.1 hz), clifford hp hu hz, h2, one_mul]
  module

lemma sub_sq (hp : IsPrimitive p) : (1 - (2 : ℝ) • p) * (1 - (2 : ℝ) • p) = 1 := by
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, hp.1, one_mul, mul_one, one_mul]; module

/-! ### The stabilizer of `p` -/

/-- The stabilizer of `p` in `F₄`. -/
def stF (p : J) : Subgroup F4 where
  carrier := {g | g p = p}
  mul_mem' {g h} hg hh := by
    change g (h p) = p
    rw [show h p = p from hh]; exact hg
  one_mem' := rfl
  inv_mem' {g} hg := F4.injective g (by rw [F4.apply_inv]; exact hg.symm)

lemma stF_mem {g : F4} (hg : g ∈ stF p) : (∀ x ∈ J0 p, g x ∈ J0 p) ∧ (∀ x ∈ W0 p, g x ∈ W0 p) ∧
    ∀ x ∈ Jh p, g x ∈ Jh p := by
  have h : g p = p := hg
  exact ⟨fun x hx => by rw [← h, mem_J0_map]; exact hx,
    fun x hx => by rw [← h, mem_W0_map]; exact hx, fun x hx => by rw [← h, mem_Jh_map]; exact hx⟩

variable (p) in
/-- The action of the stabilizer of `p` on the space `W`. -/
noncomputable def resW : stF p →* (W0 p ≃ₗᵢ[ℝ] W0 p) where
  toFun g :=
    { toFun := fun w => ⟨g.1 w, (stF_mem g.2).2.1 w w.2⟩
      invFun := fun w => ⟨g.1⁻¹ w, (stF_mem (inv_mem g.2)).2.1 w w.2⟩
      map_add' := fun x y => Subtype.ext (F4.map_add g.1 x y)
      map_smul' := fun r x => Subtype.ext (F4.map_smul g.1 x r)
      left_inv := fun x => Subtype.ext (F4.inv_apply g.1 x)
      right_inv := fun x => Subtype.ext (F4.apply_inv g.1 x)
      norm_map' := fun x => F4.norm_map g.1 x }
  map_one' := rfl
  map_mul' _ _ := rfl

lemma resW_apply (g : stF p) (w : W0 p) : (resW p g w : J) = g.1 w := rfl

lemma stF_ext (hp : IsPrimitive p) {g h : stF p} (h1 : resW p g = resW p h)
    (h2 : ∀ z ∈ Jh p, g.1 z = h.1 z) : g = h := by
  have hg : g.1 p = p := g.2
  have hh : h.1 p = p := h.2
  have e : g.1.1.toLinearMap = h.1.1.toLinearMap := by
    refine peirce_ext hp (hg.trans hh.symm) ?_ (fun w hw => ?_) h2
    · change g.1 (1 - p) = h.1 (1 - p)
      rw [F4.map_sub, F4.map_sub, F4.map_one, F4.map_one, hg, hh]
    · exact congrArg (fun T : W0 p ≃ₗᵢ[ℝ] W0 p => (T ⟨w, hw⟩ : J)) h1
  exact Subtype.ext (F4.ext fun x => congrArg (fun T : J →ₗ[ℝ] J => T x) e)

/-- The sign change of the half-space: `z = P(e - 2p)` is `1` on `p` and on `J₀(p)` and `-1` on
`J_{1/2}(p)`. -/
noncomputable def zF (hp : IsPrimitive p) : stF p :=
  ⟨sym (1 - (2 : ℝ) • p) (sub_sq hp), by
    change P (1 - (2 : ℝ) • p) p = p
    have h : (1 - (2 : ℝ) • p) * p = -p := by
      rw [sub_mul, one_mul, smul_mul_assoc, hp.1]; module
    rw [P_apply, sub_sq hp, h, mul_neg, h, one_mul]; module⟩

lemma zF_J0 (hp : IsPrimitive p) (hx : x ∈ J0 p) : (zF hp).1 x = x := by
  change P (1 - (2 : ℝ) • p) x = x
  have h : (1 - (2 : ℝ) • p) * x = x := by
    rw [sub_mul, one_mul, smul_mul_assoc, mem_J0.1 hx, smul_zero, sub_zero]
  rw [P_apply, sub_sq hp, h, h, one_mul]; module

lemma zF_Jh (hp : IsPrimitive p) (hx : x ∈ Jh p) : (zF hp).1 x = -x := by
  change P (1 - (2 : ℝ) • p) x = -x
  have h : (1 - (2 : ℝ) • p) * x = 0 := by
    rw [sub_mul, one_mul, smul_mul_assoc, mem_Jh.1 hx]; module
  rw [P_apply, sub_sq hp, h, mul_zero, one_mul]; module

lemma exists_Jh_ne_zero (hp : IsPrimitive p) : ∃ z ∈ Jh p, z ≠ 0 := by
  refine (Submodule.ne_bot_iff _).1 fun h => ?_
  have := (finrank_peirce hp).2.2
  rw [h, finrank_bot] at this
  omega

lemma zF_ne_one (hp : IsPrimitive p) : zF hp ≠ 1 := fun h => by
  obtain ⟨z, hz, h0⟩ := exists_Jh_ne_zero hp
  have h1 := zF_Jh hp hz
  rw [h] at h1
  have h2 : z = -z := h1
  have h3 : z = (1 / 2 : ℝ) • (z - -z) := by module
  exact h0 (by rw [h3, ← h2, sub_self, smul_zero])

/-- An automorphism that fixes `p` and `W` is `1` or `z`. -/
lemma eq_one_or_z (hp : IsPrimitive p) {g : stF p} (hg : resW p g = 1) : g = 1 ∨ g = zF hp := by
  have hw : ∀ w ∈ W0 p, g.1 w = w := fun w hw =>
    congrArg (fun T : W0 p ≃ₗᵢ[ℝ] W0 p => (T ⟨w, hw⟩ : J)) hg
  obtain ⟨r, hr⟩ := commutant hp (S := g.1.1.toLinearMap) (stF_mem g.2).2.2 fun w h z _ => by
    change g.1 (w * z) = w * g.1 z
    rw [F4.map_mul, hw w h]
  have hr' : ∀ z ∈ Jh p, g.1 z = r • z := hr
  obtain ⟨z, hz, h0⟩ := exists_Jh_ne_zero hp
  have h1 := F4.inner_map g.1 z z
  rw [hr' z hz, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc] at h1
  have h2 : r * r = 1 :=
    mul_right_cancel₀ (real_inner_self_pos.2 h0).ne' (h1.trans (one_mul _).symm)
  rcases mul_self_eq_one_iff.1 h2 with h3 | h3
  · left
    refine stF_ext hp (hg.trans (map_one _).symm) fun z hz => ?_
    rw [hr' z hz, h3, one_smul]; rfl
  · right
    refine stF_ext hp ?_ fun z hz => ?_
    · rw [hg]
      exact LinearIsometryEquiv.ext fun w => Subtype.ext (zF_J0 hp w.2.1).symm
    · rw [hr' z hz, h3, neg_one_smul, zF_Jh hp hz]

/-- No automorphism that fixes `p` is `-1` on `W`. -/
lemma resW_ne_neg (hp : IsPrimitive p) (g : stF p) : ¬ ∀ w ∈ W0 p, g.1 w = -w := fun hw => by
  obtain ⟨z, hz, h0⟩ := exists_Jh_ne_zero hp
  have h := anticommutant hp (S := g.1.1.toLinearMap) (stF_mem g.2).2.2 (fun w h z _ => by
    change g.1 (w * z) = -(w * g.1 z)
    rw [F4.map_mul, hw w h, neg_mul]) z hz
  exact h0 (F4.injective g.1 (h.trans (F4.map_zero g.1).symm))

/-! ### The elements `P(p + u)` generate the stabilizer -/

/-- The element `P(p + u)` of the stabilizer, for `u` in `W` with `⟨u, u⟩ = 2`. -/
noncomputable def fS (hp : IsPrimitive p) (u : W0 p) (h : ⟪(u : J), u⟫ = 2) : stF p :=
  ⟨sym (p + u) (add_sq hp u.2 h), P_add_p hp u.2 h⟩

lemma fS_W0 (hp : IsPrimitive p) {u : W0 p} (h : ⟪(u : J), u⟫ = 2) (w : W0 p) :
    resW p (fS hp u h) w = -hyp u w := by
  have h1 : resW p (fS hp u h) w = ⟪(u : J), w⟫ • u - w := Subtype.ext (P_add_W0 hp u.2 h w.2)
  have h2 : hyp u w = -(ℝ ∙ u).reflection w := Submodule.reflection_orthogonal_apply _ w
  have h3 : ‖u‖ ^ 2 = 2 := (real_inner_self_eq_norm_sq u).symm.trans h
  rw [h1, h2, neg_neg, Submodule.reflection_singleton_apply]
  change _ = 2 • (⟪u, w⟫ / ‖u‖ ^ 2) • u - w
  rw [h3, two_smul, ← add_smul]
  congr 2
  change ⟪(u : J), w⟫ = ⟪(u : J), w⟫ / 2 + ⟪(u : J), w⟫ / 2
  ring

lemma hyp_mul_hyp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) :
    hyp v * hyp v = 1 := Submodule.reflection_mul_reflection _

/-- Products of two reflections come from the stabilizer. -/
lemma fS_mul (hp : IsPrimitive p) {u v : W0 p} (hu : ⟪(u : J), u⟫ = 2) (hv : ⟪(v : J), v⟫ = 2) :
    resW p (fS hp u hu * fS hp v hv) = hyp u * hyp v := LinearIsometryEquiv.ext fun w => by
  rw [map_mul]
  change resW p (fS hp u hu) (resW p (fS hp v hv) w) = hyp u (hyp v w)
  rw [fS_W0, fS_W0, map_neg, neg_neg]

lemma exists_normal (v : W0 p) (hv : v ≠ 0) : ∃ u : W0 p, ⟪(u : J), u⟫ = 2 ∧ hyp v = hyp u ∧
    ∀ w : W0 p, ⟪v, w⟫ = 0 → ⟪(u : J), (w : J)⟫ = 0 := by
  have h1 : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv
  have h2 : 0 < √(2 / ⟪v, v⟫) := Real.sqrt_pos.2 (by positivity)
  have h3 : √(2 / ⟪v, v⟫) ^ 2 = 2 / ⟪v, v⟫ := Real.sq_sqrt (by positivity)
  refine ⟨√(2 / ⟪v, v⟫) • v, ?_, ?_, fun w hw => ?_⟩
  · change ⟪√(2 / ⟪v, v⟫) • v, √(2 / ⟪v, v⟫) • v⟫ = 2
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, ← pow_two, h3]
    field_simp
  · simp only [hyp, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ h2.ne')]
  · change ⟪√(2 / ⟪v, v⟫) • v, w⟫ = 0
    rw [inner_smul_left, hw, mul_zero]

lemma two_le_finrank (hp : IsPrimitive p) : 2 ≤ Module.finrank ℝ (W0 p) := by
  rw [(finrank_peirce hp).2.1]; norm_num

/-- There are orthogonal vectors `u`, `v` in `W` of square norm `2`. -/
lemma exists_two (hp : IsPrimitive p) : ∃ u v : W0 p, ⟪(u : J), u⟫ = 2 ∧ ⟪(v : J), v⟫ = 2 ∧
    ⟪(u : J), (v : J)⟫ = 0 := by
  obtain ⟨u, hu, -⟩ := exists_orth (two_le_finrank hp) 0
  obtain ⟨v, hv, h1⟩ := exists_orth (two_le_finrank hp) u
  obtain ⟨v', hv', -, h2⟩ := exists_normal v hv
  obtain ⟨u', hu', -, h3⟩ := exists_normal u hu
  refine ⟨u', v', hu', hv', h3 v' ?_⟩
  rw [real_inner_comm]; exact h2 u h1

/-- For orthogonal `u`, `v` the square of `P(p + u) P(p + v)` is the sign change `z`. -/
lemma fS_sq (hp : IsPrimitive p) {u v : W0 p} (hu : ⟪(u : J), u⟫ = 2) (hv : ⟪(v : J), v⟫ = 2)
    (h : ⟪(u : J), (v : J)⟫ = 0) :
    (fS hp u hu * fS hp v hv) * (fS hp u hu * fS hp v hv) = zF hp := by
  refine stF_ext hp ?_ fun x hx => ?_
  · rw [map_mul, fS_mul]
    refine LinearIsometryEquiv.ext fun w => ?_
    have e : resW p (zF hp) w = w := Subtype.ext (zF_J0 hp w.2.1)
    rw [e]
    have h1 : ∀ w : W0 p, hyp u w = w - ⟪(u : J), w⟫ • u := fun w => by
      have h1 : resW p (fS hp u hu) w = ⟪(u : J), w⟫ • u - w :=
        Subtype.ext (P_add_W0 hp u.2 hu w.2)
      rw [← neg_neg (hyp u w), ← fS_W0 hp hu, h1, neg_sub]
    have h2 : ∀ w : W0 p, hyp v w = w - ⟪(v : J), w⟫ • v := fun w => by
      have h1 : resW p (fS hp v hv) w = ⟪(v : J), w⟫ • v - w :=
        Subtype.ext (P_add_W0 hp v.2 hv w.2)
      rw [← neg_neg (hyp v w), ← fS_W0 hp hv, h1, neg_sub]
    change hyp u (hyp v (hyp u (hyp v w))) = w
    have hu' : ⟪(u : J), ((u : W0 p) : J)⟫ = 2 := hu
    have h' : ⟪(v : J), (u : J)⟫ = 0 := by rw [real_inner_comm]; exact h
    have k : ∀ (a : J) (w w' : W0 p) (r : ℝ), ⟪a, ((w - r • w' : W0 p) : J)⟫ =
        ⟪a, (w : J)⟫ - r * ⟪a, (w' : J)⟫ := fun a w w' r => by
      change ⟪a, (w : J) - r • (w' : J)⟫ = _
      rw [inner_sub_right, inner_smul_right]
    simp only [h1, h2, k, hu, hv, h, h']
    module
  · have e : ∀ (u : W0 p) (hu : ⟪(u : J), u⟫ = 2), ∀ x ∈ Jh p,
        (fS hp u hu).1 x = (2 : ℝ) • ((u : J) * x) := fun u hu x hx => P_add_Jh hp u.2 hu hx
    have m : ∀ (u : W0 p), ∀ x ∈ Jh p, (2 : ℝ) • ((u : J) * x) ∈ Jh p := fun u x hx =>
      (Jh p).smul_mem _ (J0_mul_Jh hp u.2.1 hx)
    change (fS hp u hu).1 ((fS hp v hv).1 ((fS hp u hu).1 ((fS hp v hv).1 x))) = _
    rw [e v hv x hx, e u hu _ (m v x hx), e v hv _ (m u _ (m v x hx)),
      e u hu _ (m v _ (m u _ (m v x hx))), zF_Jh hp hx]
    simp only [mul_smul_comm, smul_smul]
    have h1 := clifford_polar hp u.2 v.2 (J0_mul_Jh hp v.2.1 hx)
    rw [h, clifford hp v.2 hx, hv, mul_smul_comm] at h1
    have h2 : (v : J) * ((u : J) * ((v : J) * x)) = (-(2 / 8) : ℝ) • ((u : J) * x) := by
      rw [eq_sub_of_add_eq' h1]; module
    rw [h2, mul_smul_comm, clifford hp u.2 hx, hu]
    module

/-- A subgroup of the stabilizer that contains all products `P(p + u) P(p + v)` is the whole
stabilizer. -/
theorem stF_generated (hp : IsPrimitive p) {C : Subgroup (stF p)} (hC : ∀ (u v : W0 p)
    (hu : ⟪(u : J), u⟫ = 2) (hv : ⟪(v : J), v⟫ = 2), fS hp u hu * fS hp v hv ∈ C) : C = ⊤ := by
  obtain ⟨u₀, v₀, hu, hv, huv⟩ := exists_two hp
  have hz : zF hp ∈ C := by
    rw [← fS_sq hp hu hv huv]; exact C.mul_mem (hC _ _ hu hv) (hC _ _ hu hv)
  have key : ∀ T : W0 p ≃ₗᵢ[ℝ] W0 p, (∃ h ∈ C, T = resW p h) ∨
      ∃ h ∈ C, T = hyp u₀ * resW p h := by
    intro T
    obtain ⟨l, -, rfl⟩ := T.reflections_generate_dim
    induction l with
    | nil => exact Or.inl ⟨1, C.one_mem, (map_one _).symm⟩
    | cons v l ih =>
      rw [List.map_cons, List.prod_cons]
      change (∃ h ∈ C, hyp v * _ = resW p h) ∨ ∃ h ∈ C, hyp v * _ = hyp u₀ * resW p h
      by_cases h0 : v = 0
      · rw [h0, hyp_zero]; simpa only [one_mul] using ih
      obtain ⟨u, h2, h3, -⟩ := exists_normal v h0
      rw [h3]
      rcases ih with ⟨h, hh, e⟩ | ⟨h, hh, e⟩
      · refine Or.inr ⟨fS hp u₀ hu * fS hp u h2 * h, C.mul_mem (hC _ _ hu h2) hh, ?_⟩
        rw [e, map_mul, fS_mul, ← mul_assoc, ← mul_assoc, hyp_mul_hyp, one_mul]
      · refine Or.inl ⟨fS hp u h2 * fS hp u₀ hu * h, C.mul_mem (hC _ _ h2 hu) hh, ?_⟩
        rw [e, map_mul, fS_mul, mul_assoc]
  rw [Subgroup.eq_top_iff']
  intro g
  rcases key (resW p g) with ⟨h, hh, e⟩ | ⟨h, hh, e⟩
  · have h1 : resW p (g * h⁻¹) = 1 := by rw [map_mul, map_inv, e, mul_inv_cancel]
    have h2 : g * h⁻¹ ∈ C := by
      rcases eq_one_or_z hp h1 with h3 | h3 <;> rw [h3]
      exacts [C.one_mem, hz]
    rw [← inv_mul_cancel_right g h]
    exact C.mul_mem h2 hh
  · exfalso
    refine resW_ne_neg hp (fS hp u₀ hu * (g * h⁻¹)) fun w hw => ?_
    have h1 : resW p (g * h⁻¹) = hyp u₀ := by rw [map_mul, map_inv, e, mul_inv_cancel_right]
    have h2 : resW p (fS hp u₀ hu * (g * h⁻¹)) ⟨w, hw⟩ = -⟨w, hw⟩ := by
      rw [map_mul, h1]
      change resW p (fS hp u₀ hu) (hyp u₀ ⟨w, hw⟩) = _
      rw [fS_W0]
      exact congrArg (fun T : W0 p ≃ₗᵢ[ℝ] W0 p => -T ⟨w, hw⟩) (hyp_mul_hyp u₀)
    exact congrArg Subtype.val h2

/-! ### The image, the kernel and the center -/

/-- The determinant as a homomorphism. -/
noncomputable def idetH {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (E ≃ₗᵢ[ℝ] E) →* ℝ where
  toFun := idet
  map_one' := idet_one
  map_mul' := idet_mul

lemma idet_neg (hp : IsPrimitive p) {S T : W0 p ≃ₗᵢ[ℝ] W0 p} (h : ∀ w, S w = -T w) :
    idet S = -idet T := by
  have e : S.toLinearEquiv.toLinearMap = (-1 : ℝ) • T.toLinearEquiv.toLinearMap :=
    LinearMap.ext fun w => (h w).trans (neg_one_smul ℝ (T w)).symm
  rw [idet, e, LinearMap.det_smul, (finrank_peirce hp).2.1, idet]
  norm_num

/-- The stabilizer of `p` acts on `W` by operators of determinant `1`. -/
lemma idet_resW (hp : IsPrimitive p) (g : stF p) : idet (resW p g) = 1 := by
  have h : ((idetH (E := W0 p)).comp (resW p)).ker = ⊤ := stF_generated hp fun u v hu hv => by
    rw [MonoidHom.mem_ker]
    change idet (resW p (fS hp u hu * fS hp v hv)) = 1
    have hne : ∀ u : W0 p, ⟪(u : J), u⟫ = 2 → u ≠ 0 := fun u hu h => by
      rw [h] at hu
      have h1 : (0 : ℝ) = 2 := (inner_zero_left (𝕜 := ℝ) (0 : J)).symm.trans hu
      norm_num at h1
    rw [fS_mul, idet_mul, idet_hyp (hne u hu), idet_hyp (hne v hv)]; norm_num
  exact MonoidHom.mem_ker.1 (h ▸ Subgroup.mem_top g : g ∈ ((idetH (E := W0 p)).comp (resW p)).ker)

/-- Every operator of determinant `1` on `W` comes from the stabilizer of `p`. -/
lemma exists_resW (hp : IsPrimitive p) {T : W0 p ≃ₗᵢ[ℝ] W0 p} (hT : idet T = 1) :
    ∃ g : stF p, resW p g = T := by
  obtain ⟨u₀, -, hu, -, -⟩ := exists_two hp
  have key : ∀ T : W0 p ≃ₗᵢ[ℝ] W0 p, (∃ g, resW p g = T) ∨
      ∃ g, ∀ w, T w = -resW p g w := by
    intro T
    obtain ⟨l, -, rfl⟩ := T.reflections_generate_dim
    induction l with
    | nil => exact Or.inl ⟨1, map_one _⟩
    | cons v l ih =>
      rw [List.map_cons, List.prod_cons]
      change (∃ g, _ = hyp v * _) ∨
        ∃ g, ∀ w, hyp v ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod w) = _
      by_cases h0 : v = 0
      · rw [h0, hyp_zero, one_mul]; exact ih
      obtain ⟨u, h2, h3, -⟩ := exists_normal v h0
      rw [h3]
      have h4 : ∀ w, hyp u w = -resW p (fS hp u h2) w := fun w => by rw [fS_W0, neg_neg]
      rcases ih with ⟨g, e⟩ | ⟨g, e⟩
      · refine Or.inr ⟨fS hp u h2 * g, fun w => ?_⟩
        rw [← e, h4, map_mul]; rfl
      · refine Or.inl ⟨fS hp u h2 * g, LinearIsometryEquiv.ext fun w => ?_⟩
        change _ = hyp u ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod w)
        rw [e, map_neg, h4, neg_neg, map_mul]; rfl
  rcases key T with h | ⟨g, hg⟩
  · exact h
  · rw [idet_neg hp hg, idet_resW hp] at hT
    norm_num at hT

/-- An element of the center of the stabilizer is `1` or `z`. -/
lemma center_eq (hp : IsPrimitive p) (g : stF p) :
    g ∈ Subgroup.center (stF p) ↔ g = 1 ∨ g = zF hp := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    -- every vector of `W` is an eigenvector
    have h1 : ∀ v : W0 p, v ≠ 0 → ∃ r : ℝ, resW p g v = r • v := fun v hv => by
      obtain ⟨u, hu, hvu, -⟩ := exists_normal v hv
      have h2 := congrArg (fun T : W0 p ≃ₗᵢ[ℝ] W0 p => T v)
        (congrArg (resW p) (h (fS hp u hu)))
      rw [map_mul, map_mul] at h2
      have h3 : resW p (fS hp u hu) (resW p g v) = resW p g (resW p (fS hp u hu) v) := h2
      rw [fS_W0, fS_W0, ← hvu, hyp_self, neg_neg] at h3
      have h4 : (ℝ ∙ v).reflection (resW p g v) = resW p g v := by
        have h5 : hyp v (resW p g v) = -(ℝ ∙ v).reflection (resW p g v) :=
          Submodule.reflection_orthogonal_apply _ _
        rwa [h5, neg_neg] at h3
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ((Submodule.reflection_eq_self_iff _).1 h4)
      exact ⟨r, hr.symm⟩
    obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := (resW p g).toLinearEquiv.toLinearMap) fun v hv => by
        have hv0 : v ≠ 0 := hv.ne_zero 0
        obtain ⟨r, hr⟩ := h1 v hv0
        exact (LinearIndependent.pair_iff' hv0).1 hv r hr.symm
    have h2 : ∀ w, resW p g w = c • w := fun w => congrArg (fun T : Module.End ℝ (W0 p) => T w) hc
    obtain ⟨u, -, hu, -, -⟩ := exists_two hp
    have h3 : ⟪(resW p g u : J), resW p g u⟫ = ⟪(u : J), u⟫ := (resW p g).inner_map_map u u
    rw [h2] at h3
    change ⟪c • (u : J), c • (u : J)⟫ = _ at h3
    rw [inner_smul_left, inner_smul_right, hu, RCLike.conj_to_real] at h3
    have h4 : c * c = 1 := by linarith
    rcases mul_self_eq_one_iff.1 h4 with h5 | h5
    · exact eq_one_or_z hp (LinearIsometryEquiv.ext fun w => by rw [h2, h5, one_smul]; rfl)
    · refine absurd (fun w hw => ?_) (resW_ne_neg hp g)
      have h6 := congrArg Subtype.val (h2 ⟨w, hw⟩)
      rw [h5, neg_one_smul] at h6
      exact h6
  · rintro (rfl | rfl) k
    · rw [mul_one, one_mul]
    · refine stF_ext hp ?_ fun x hx => ?_
      · refine LinearIsometryEquiv.ext fun w => Subtype.ext ?_
        change k.1 ((zF hp).1 w) = (zF hp).1 (k.1 w)
        rw [zF_J0 hp w.2.1, zF_J0 hp ((stF_mem k.2).1 w w.2.1)]
      · change k.1 ((zF hp).1 x) = (zF hp).1 (k.1 x)
        rw [zF_Jh hp hx, zF_Jh hp ((stF_mem k.2).2.2 x hx), F4.map_neg]

end AlbertPairChannels
