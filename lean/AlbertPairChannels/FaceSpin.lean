/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 4.14 (2) and (3): the stabilizer of a primitive idempotent `p` in `F₄` is a path
connected double covering of `SO(9)`, and the automorphisms of the rank-two algebra `J₁(c)`,
`c = e - p`, act on its traceless part as `O(9)`, with the component `SO(9)` of the identity.

The products of two of the elements `P(p + u)` generate the stabilizer (`stF_generated`), and `u`
moves on a sphere, which is path connected. This describes the group `Spin(9)`; the identification
with a group that is defined by the Clifford algebra is not made.
-/
import AlbertPairChannels.FaceGroup
import AlbertPairChannels.Diagonal
import Mathlib.Analysis.Normed.Module.Connected

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace Pointwise

variable {p x y z u v w s : J}

/-! ### Connectedness -/

variable (p) in
/-- The stabilizer of `p` as a set of operators. -/
def setStF : Set (J →L[ℝ] J) := {A | ∃ g ∈ stF p, A = F4.toCLM g}

lemma toCLM_mul (g h : F4) : F4.toCLM (g * h) = F4.toCLM g * F4.toCLM h := rfl

lemma toCLM_mem (g : stF p) : F4.toCLM g.1 ∈ setStF p := ⟨g.1, g.2, rfl⟩

lemma continuous_mul_J {f g : J → J} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun s => f s * g s := (mulC.continuous.comp hf).clm_apply hg

lemma continuous_P (x : J) : Continuous fun s : J => P s x := by
  have h := @continuous_mul_J
  have h1 : Continuous fun s : J => s * (s * x) :=
    h continuous_id (h continuous_id continuous_const)
  have h2 : Continuous fun s : J => (s * s) * x :=
    h (h continuous_id continuous_id) continuous_const
  exact (h1.const_smul (2 : ℝ)).sub h2

/-- The elements `P(p + u)` and `P(p + v)` are joined by a path in the stabilizer. -/
lemma joined_fS (hp : IsPrimitive p) {u v : W0 p} (hu : ⟪(u : J), u⟫ = 2)
    (hv : ⟪(v : J), v⟫ = 2) :
    JoinedIn (setStF p) (F4.toCLM (fS hp u hu).1) (F4.toCLM (fS hp v hv).1) := by
  have hr : 1 < Module.rank ℝ (W0 p) := by
    rw [← Module.finrank_eq_rank, (finrank_peirce hp).2.1]; norm_num
  have hS := isPathConnected_sphere hr 0 (Real.sqrt_nonneg 2)
  have hm : ∀ u : W0 p, u ∈ Metric.sphere (0 : W0 p) √2 ↔ ⟪(u : J), u⟫ = 2 := fun u => by
    rw [mem_sphere_zero_iff_norm]
    have h1 : ⟪(u : J), u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
    rw [h1, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg u), pow_two]
    exact eq_comm
  let F : W0 p → J →L[ℝ] J := fun u => (P (p + u)).toContinuousLinearMap
  have hF : Continuous F := by
    rw [continuous_clm_apply]
    intro x
    exact (continuous_P x).comp (continuous_const.add continuous_subtype_val)
  have h := (hS.joinedIn u ((hm u).2 hu) v ((hm v).2 hv)).map hF.continuousOn
  refine h.mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact toCLM_mem (fS hp w ((hm w).1 hw))

/-- The stabilizer of `p` is path connected. -/
theorem isPathConnected_stF (hp : IsPrimitive p) : IsPathConnected (setStF p) := by
  have hmul : setStF p * setStF p ⊆ setStF p := by
    rintro _ ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨g * h, mul_mem hg hh, rfl⟩
  let C : Subgroup (stF p) :=
    { carrier := {g | JoinedIn (setStF p) 1 (F4.toCLM g.1)}
      mul_mem' := fun {g h} hg hh => by
        have h1 := (JoinedIn.mul hg hh).mono hmul
        rw [one_mul] at h1
        exact h1
      one_mem' := JoinedIn.refl (toCLM_mem 1)
      inv_mem' := fun {g} hg => by
        have h1 := (JoinedIn.mul (JoinedIn.refl (toCLM_mem g⁻¹)) hg).mono hmul
        have h2 : F4.toCLM (g⁻¹).1 * F4.toCLM g.1 = 1 := by
          rw [← toCLM_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
        rw [mul_one, h2] at h1
        exact h1.symm }
  have hC : C = ⊤ := stF_generated hp fun u v hu hv => by
    have h1 := (JoinedIn.mul (joined_fS hp hv hu)
      (JoinedIn.refl (toCLM_mem (fS hp v hv)))).mono hmul
    have h2 : F4.toCLM (fS hp v hv).1 * F4.toCLM (fS hp v hv).1 = 1 :=
      ContinuousLinearMap.ext fun x => P_sq (add_sq hp v.2 hv) x
    rw [h2] at h1
    exact h1
  refine ⟨1, toCLM_mem 1, fun {A} hA => ?_⟩
  obtain ⟨g, hg, rfl⟩ := hA
  exact (hC ▸ Subgroup.mem_top (⟨g, hg⟩ : stF p) : (⟨g, hg⟩ : stF p) ∈ C)

/-- **Proposition 4.14 (3)**: let `p` be a primitive idempotent, `c = e - p`. The restriction to the
nine-dimensional space `W` of the traceless elements of `J₁(c)` maps the stabilizer of `p` in `F₄`
onto `SO(W) ≅ SO(9)`, with a kernel of two elements `1` and `z`; the kernel is the center of the
stabilizer; the stabilizer is path connected. So it is a connected double covering of `SO(9)`,
the group `Spin(9)` of the paper. The central element `z ≠ 1` is the identity on `J₁(c)` and
`-1` on the sixteen-dimensional space `J_{1/2}(p)`. -/
theorem face_stabilizer (hp : IsPrimitive p) :
    (∀ T : W0 p ≃ₗᵢ[ℝ] W0 p, (∃ g, resW p g = T) ↔ idet T = 1) ∧
    (∀ g, resW p g = 1 ↔ g = 1 ∨ g = zF hp) ∧
    (∀ g, g ∈ Subgroup.center (stF p) ↔ g = 1 ∨ g = zF hp) ∧
    IsPathConnected (setStF p) ∧ zF hp ≠ 1 ∧ (∀ x ∈ J1 (1 - p), (zF hp).1 x = x) ∧
    ∀ x ∈ Jh p, (zF hp).1 x = -x := by
  refine ⟨fun T => ⟨?_, exists_resW hp⟩, fun g => ⟨eq_one_or_z hp, ?_⟩, center_eq hp,
    isPathConnected_stF hp, zF_ne_one hp, fun x hx => ?_, fun x => zF_Jh hp⟩
  · rintro ⟨g, rfl⟩; exact idet_resW hp g
  · rintro (rfl | rfl)
    · exact map_one _
    · exact LinearIsometryEquiv.ext fun w => Subtype.ext (zF_J0 hp w.2.1)
  · rw [J1_eq, sub_sub_cancel] at hx
    exact zF_J0 hp hx

/-- `SO(W)` is path connected. -/
theorem isPathConnected_SO (hp : IsPrimitive p) : IsPathConnected (setSO (W0 p)) := by
  let R : (J →L[ℝ] J) → (W0 p →L[ℝ] W0 p) := fun A =>
    ((W0 p).orthogonalProjectionOnto.comp A).comp (W0 p).subtypeL
  have hR : Continuous R := by fun_prop
  have h : R '' setStF p = setSO (W0 p) := by
    have h1 : ∀ g : stF p, R (F4.toCLM g.1) = (resW p g : W0 p ≃L[ℝ] W0 p) := fun g =>
      ContinuousLinearMap.ext fun w =>
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (resW p g w)
    ext A
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨resW p ⟨g, hg⟩, idet_resW hp _, h1 ⟨g, hg⟩⟩
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨g, rfl⟩ := exists_resW hp hT
      exact ⟨_, toCLM_mem g, h1 g⟩
  rw [← h]
  exact (isPathConnected_stF hp).image hR

/-! ### The automorphisms of the rank-two algebra -/

/-- The automorphism group of the algebra `J₀(p) = J₁(e - p)`: the linear bijections that respect
the relation `x ∘ y = z`. -/
def faceAut (p : J) : Subgroup (J0 p ≃ₗ[ℝ] J0 p) where
  carrier := {φ | ∀ x y z : J0 p, (x : J) * y = z ↔ (φ x : J) * φ y = φ z}
  mul_mem' {φ ψ} hφ hψ x y z := (hψ x y z).trans (hφ _ _ _)
  one_mem' _ _ _ := Iff.rfl
  inv_mem' {φ} hφ x y z := by
    have h := hφ (φ.symm x) (φ.symm y) (φ.symm z)
    rw [φ.apply_symm_apply, φ.apply_symm_apply, φ.apply_symm_apply] at h
    exact h.symm

/-- The unit `c = e - p` of `J₀(p)`. -/
noncomputable def unitF (hp : IsPrimitive p) : J0 p := ⟨1 - p, compl_mem hp⟩

lemma faceAut_unit (hp : IsPrimitive p) {φ : J0 p ≃ₗ[ℝ] J0 p} (h : φ ∈ faceAut p) :
    φ (unitF hp) = unitF hp := by
  have h1 := (h (unitF hp) (φ.symm (unitF hp)) (φ.symm (unitF hp))).1 (compl_mul (φ.symm _).2)
  rw [φ.apply_symm_apply] at h1
  refine Subtype.ext ?_
  rw [← h1, mul_comm]
  exact (compl_mul (φ (unitF hp)).2).symm

/-- An automorphism preserves the trace-free part and its inner product. -/
lemma faceAut_W0 (hp : IsPrimitive p) {φ : J0 p ≃ₗ[ℝ] J0 p} (h : φ ∈ faceAut p) (w : W0 p) :
    (φ ⟨w, w.2.1⟩ : J) ∈ W0 p ∧ ‖(φ ⟨w, w.2.1⟩ : J)‖ = ‖w‖ := by
  obtain ⟨y, hy⟩ : ∃ y, y = φ ⟨w, w.2.1⟩ := ⟨_, rfl⟩
  rw [← hy]
  have hc0 : (1 : J) - p ≠ 0 := fun h0 => by
    have := hp.compl.2
    rw [h0, map_zero] at this
    norm_num at this
  have h1 : (y : J) * y = (⟪(w : J), w⟫ / 2) • (1 - p) := by
    have h2 := (h ⟨w, w.2.1⟩ ⟨w, w.2.1⟩ ((⟪(w : J), w⟫ / 2) • unitF hp)).1 (W0_mul hp w.2 w.2)
    rw [map_smul, faceAut_unit hp h, ← hy] at h2
    exact h2
  have h2 := J0_mul hp y.2 y.2
  have ht : tr (y : J) = 0 := by
    by_contra h0
    -- `y` is a multiple of the unit, and so is `w`
    obtain ⟨k, hk⟩ : ∃ k : ℝ, (y : J) = k • (1 - p) := by
      refine ⟨(tr (y : J))⁻¹ *
        (⟪(w : J), w⟫ / 2 - (⟪(y : J), y⟫ - tr (y : J) * tr (y : J)) / 2), ?_⟩
      have h3 : tr (y : J) • (y : J) =
          (⟪(w : J), w⟫ / 2 - (⟪(y : J), y⟫ - tr (y : J) * tr (y : J)) / 2) • (1 - p) := by
        rw [sub_smul, ← h1, h2]; module
      rw [mul_smul, ← h3, smul_smul, inv_mul_cancel₀ h0, one_smul]
    have h4 : φ ⟨w, w.2.1⟩ = φ (k • unitF hp) := by
      rw [map_smul, faceAut_unit hp h, ← hy]; exact Subtype.ext hk
    have h5 : (w : J) = k • (1 - p) := congrArg Subtype.val (φ.injective h4)
    have h6 := (mem_W0.1 w.2).2
    rw [h5, map_smul, hp.compl.2, smul_eq_mul] at h6
    have h7 : k = 0 := by linarith
    rw [hk, h7, zero_smul, map_zero] at h0
    exact h0 rfl
  refine ⟨⟨y.2, mem_V.2 ht⟩, ?_⟩
  rw [h1, ht] at h2
  have h3 : (⟪(w : J), w⟫ / 2 - ⟪(y : J), y⟫ / 2) • ((1 : J) - p) = 0 := by
    rw [sub_smul, h2]; module
  have h4 := (smul_eq_zero.1 h3).resolve_right hc0
  have h5 : ‖(y : J)‖ ^ 2 = ‖(w : J)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h5

/-- The restriction of an automorphism of `J₀(p)` to the traceless part. -/
noncomputable def faceRes (hp : IsPrimitive p) : faceAut p →* (W0 p ≃ₗᵢ[ℝ] W0 p) where
  toFun φ :=
    { toFun := fun w => ⟨φ.1 ⟨w, w.2.1⟩, (faceAut_W0 hp φ.2 w).1⟩
      invFun := fun w => ⟨φ.1.symm ⟨w, w.2.1⟩, (faceAut_W0 hp (inv_mem φ.2) w).1⟩
      map_add' := fun x y => Subtype.ext
        (congrArg Subtype.val (map_add φ.1 ⟨x, x.2.1⟩ ⟨y, y.2.1⟩) :)
      map_smul' := fun r x => Subtype.ext (congrArg Subtype.val (map_smul φ.1 r ⟨x, x.2.1⟩) :)
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (φ.1.symm_apply_apply ⟨x, x.2.1⟩) :)
      right_inv := fun x => Subtype.ext (congrArg Subtype.val (φ.1.apply_symm_apply ⟨x, x.2.1⟩) :)
      norm_map' := fun x => (faceAut_W0 hp φ.2 x).2 }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The traceless part of an element of `J₀(p)`. -/
noncomputable def prW (hp : IsPrimitive p) : J0 p →ₗ[ℝ] W0 p where
  toFun x := ⟨x - (tr (x : J) / 2) • (1 - p),
    mem_W0.2 ⟨(J0 p).sub_mem x.2 ((J0 p).smul_mem _ (compl_mem hp)), by
      rw [map_sub, map_smul, hp.compl.2, smul_eq_mul]; ring⟩⟩
  map_add' x y := Subtype.ext <| by
    change (x : J) + y - (tr ((x : J) + y) / 2) • (1 - p) =
      (x - (tr (x : J) / 2) • (1 - p)) + (y - (tr (y : J) / 2) • (1 - p))
    rw [map_add]; module
  map_smul' r x := Subtype.ext <| by
    change r • (x : J) - (tr (r • (x : J)) / 2) • (1 - p) = r • (x - (tr (x : J) / 2) • (1 - p))
    rw [map_smul, smul_eq_mul]; module

/-- The extension of an operator on the traceless part to `J₀(p)`, by the identity on `c`. -/
noncomputable def extW (hp : IsPrimitive p) (T : W0 p ≃ₗᵢ[ℝ] W0 p) : J0 p →ₗ[ℝ] J0 p where
  toFun x := ⟨(tr (x : J) / 2) • (1 - p) + T (prW hp x),
    (J0 p).add_mem ((J0 p).smul_mem _ (compl_mem hp)) (T (prW hp x)).2.1⟩
  map_add' x y := Subtype.ext <| by
    change (tr ((x : J) + y) / 2) • (1 - p) + (T (prW hp (x + y)) : J) =
      ((tr (x : J) / 2) • (1 - p) + T (prW hp x)) + ((tr (y : J) / 2) • (1 - p) + T (prW hp y))
    rw [map_add, map_add, map_add, Submodule.coe_add]; module
  map_smul' r x := Subtype.ext <| by
    change (tr (r • (x : J)) / 2) • (1 - p) + (T (prW hp (r • x)) : J) =
      r • ((tr (x : J) / 2) • (1 - p) + (T (prW hp x) : J))
    rw [map_smul, map_smul, map_smul, Submodule.coe_smul, smul_eq_mul]; module

lemma extW_apply (hp : IsPrimitive p) (T : W0 p ≃ₗᵢ[ℝ] W0 p) (x : J0 p) :
    (extW hp T x : J) = (tr (x : J) / 2) • (1 - p) + T (prW hp x) := rfl

lemma tr_extW (hp : IsPrimitive p) (T : W0 p ≃ₗᵢ[ℝ] W0 p) (x : J0 p) :
    tr (extW hp T x : J) = tr (x : J) := by
  rw [extW_apply, map_add, map_smul, hp.compl.2, (mem_W0.1 (T (prW hp x)).2).2, smul_eq_mul]; ring

lemma prW_extW (hp : IsPrimitive p) (T : W0 p ≃ₗᵢ[ℝ] W0 p) (x : J0 p) :
    prW hp (extW hp T x) = T (prW hp x) := Subtype.ext <| by
  change (extW hp T x : J) - (tr (extW hp T x : J) / 2) • (1 - p) = _
  rw [tr_extW, extW_apply]; abel

lemma extW_extW (hp : IsPrimitive p) {S T : W0 p ≃ₗᵢ[ℝ] W0 p} (h : ∀ w, S (T w) = w)
    (x : J0 p) : extW hp S (extW hp T x) = x := Subtype.ext <| by
  rw [extW_apply, tr_extW, prW_extW, h]
  change _ + ((x : J) - (tr (x : J) / 2) • (1 - p)) = x
  abel

lemma inner_extW (hp : IsPrimitive p) (T : W0 p ≃ₗᵢ[ℝ] W0 p) (x y : J0 p) :
    ⟪(extW hp T x : J), extW hp T y⟫ = ⟪(x : J), y⟫ := by
  have hw : ∀ w : W0 p, ⟪(1 : J) - p, (w : J)⟫ = 0 := fun w => by
    rw [inner_compl w.2.1]; exact (mem_W0.1 w.2).2
  have hw' : ∀ w : W0 p, ⟪(w : J), (1 : J) - p⟫ = 0 := fun w => by rw [real_inner_comm]; exact hw w
  have h1 : ⟪(T (prW hp x) : J), (T (prW hp y) : J)⟫ = ⟪(prW hp x : J), (prW hp y : J)⟫ :=
    T.inner_map_map _ _
  have h2 : ∀ x : J0 p, (x : J) = (tr (x : J) / 2) • (1 - p) + (prW hp x : J) := fun x => by
    change _ = _ + ((x : J) - (tr (x : J) / 2) • (1 - p))
    abel
  conv_rhs => rw [h2 x, h2 y]
  rw [extW_apply, extW_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hw, hw', h1]

lemma extW_mul (hp : IsPrimitive p) (T : W0 p ≃ₗᵢ[ℝ] W0 p) (x y : J0 p) :
    (extW hp T x : J) * extW hp T y =
      extW hp T ((tr (x : J) / 2) • y + (tr (y : J) / 2) • x +
        ((⟪(x : J), y⟫ - tr (x : J) * tr (y : J)) / 2) • unitF hp) := by
  have hu : (extW hp T (unitF hp) : J) = 1 - p := by
    have h1 : prW hp (unitF hp) = 0 := Subtype.ext <| by
      change (1 : J) - p - (tr (1 - p) / 2) • (1 - p) = 0
      rw [hp.compl.2]; module
    rw [extW_apply, h1, map_zero]
    change (tr (1 - p) / 2) • (1 - p) + (0 : J) = 1 - p
    rw [hp.compl.2]; module
  rw [J0_mul hp (extW hp T x).2 (extW hp T y).2, tr_extW, tr_extW, inner_extW, map_add, map_add,
    map_smul, map_smul, map_smul]
  change _ = (tr (x : J) / 2) • (extW hp T y : J) + (tr (y : J) / 2) • (extW hp T x : J) +
    ((⟪(x : J), y⟫ - tr (x : J) * tr (y : J)) / 2) • (extW hp T (unitF hp) : J)
  rw [hu]

lemma faceRes_bijective (hp : IsPrimitive p) : Function.Bijective (faceRes hp) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro φ hφ
    refine Subtype.ext (LinearEquiv.ext fun x => ?_)
    have h1 : x = (tr (x : J) / 2) • unitF hp + ⟨prW hp x, (prW hp x).2.1⟩ := Subtype.ext <| by
      change (x : J) = (tr (x : J) / 2) • (1 - p) + ((x : J) - (tr (x : J) / 2) • (1 - p))
      abel
    have h2 : φ.1 ⟨prW hp x, (prW hp x).2.1⟩ = ⟨prW hp x, (prW hp x).2.1⟩ := Subtype.ext
      (congrArg (fun T : W0 p ≃ₗᵢ[ℝ] W0 p => (T (prW hp x) : J)) hφ)
    have h3 : φ.1 x = x := by
      conv_lhs => rw [h1]
      rw [map_add, map_smul, faceAut_unit hp φ.2, h2, ← h1]
    exact h3
  · intro T
    let e : J0 p ≃ₗ[ℝ] J0 p :=
      { extW hp T with
        invFun := extW hp T⁻¹
        left_inv := extW_extW hp fun w => T.symm_apply_apply w
        right_inv := extW_extW hp fun w => T.apply_symm_apply w }
    have he : ∀ x, e x = extW hp T x := fun x => rfl
    refine ⟨⟨e, fun x y z => ?_⟩, LinearIsometryEquiv.ext fun w => Subtype.ext ?_⟩
    · rw [he, he, he, extW_mul, J0_mul hp x.2 y.2]
      constructor
      · intro h; congr 2; exact Subtype.ext h
      · intro h
        exact congrArg Subtype.val (e.injective (Subtype.ext h))
    · change (extW hp T ⟨w, w.2.1⟩ : J) = T w
      have h1 : prW hp ⟨w, w.2.1⟩ = w := Subtype.ext <| by
        change (w : J) - (tr (w : J) / 2) • (1 - p) = w
        rw [(mem_W0.1 w.2).2, zero_div, zero_smul, sub_zero]
      rw [extW_apply, h1]
      change (tr (w : J) / 2) • (1 - p) + (T w : J) = T w
      rw [(mem_W0.1 w.2).2, zero_div, zero_smul, zero_add]

/-- **Proposition 4.14 (2)**: let `c = e - p` be an idempotent of rank two and `W` the traceless
part of `J₁(c) = J₀(p)`, of dimension nine. The restriction to `W` is an isomorphism of the
automorphism group of `J₁(c)` onto the group `O(W)`; the connected component of the identity in
`O(W)` is `SO(W)`; and the ring of the polynomials on `W` that are invariant under `SO(W)` is
`ℝ[q]`, free on the quadratic generator `q(x) = ⟨x, x⟩`. -/
theorem face_automorphisms (hp : IsPrimitive p) :
    (∃ Φ : faceAut p ≃* (W0 p ≃ₗᵢ[ℝ] W0 p), ∀ φ w, (Φ φ w : J) = φ.1 ⟨w, w.2.1⟩) ∧
    connectedComponentIn (setO (W0 p)) 1 = setSO (W0 p) ∧ Module.finrank ℝ (W0 p) = 9 ∧
    invSO (W0 p) = Algebra.adjoin ℝ {qE (W0 p)} ∧ Transcendental ℝ (qE (W0 p)) :=
  ⟨⟨MulEquiv.ofBijective _ (faceRes_bijective hp), fun _ _ => rfl⟩,
    component_one (isPathConnected_SO hp).isConnected.isPreconnected, (finrank_peirce hp).2.1,
    invariants_SO (two_le_finrank hp)⟩

end AlbertPairChannels
