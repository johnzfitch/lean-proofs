/-
"The Householder Seam is the Self-Cup of the Tautological Class", Corollary 10.1, third sentence:
the linear projective planes in `ℝP^{m-1}`, `m ≥ 3`, are closed nonorientable surfaces on which the class
`a²` is not zero.

* `map_projMap_aRP`: an injective linear map `L : ℝ^n → ℝ^m` gives a map `[u] ↦ [L u]` of the
  projective spaces, and the class `a` of `ℝP^{m-1}` restricts to the class `a` of `ℝP^{n-1}`.
* `linesIn W` is the set of the lines in a subspace `W ⊂ ℝ^m`. For `dim W = n` it is homeomorphic to
  `ℝP^{n-1}`, and `a` restricts to `a` (`linesIn_homeo`).
* `projective_plane`: for `dim W = 3` the set `linesIn W` is a closed surface, `a²` restricts to a
  nonzero class on it, and it is not orientable.
* `not_isClosedOrientableSurface_RP3`, `plane9_not_orientable`: the case of `ℝP²`.
-/
import HouseholderSeam.OrientableSurface
import HouseholderSeam.PlaneTriangulation

namespace HouseholderSeam

noncomputable section

open Set Topology Module

variable {n m : ℕ}

/-! ### Linear maps -/

/-- The map `[u] ↦ [L u]` of an injective linear map `L : ℝ^n → ℝ^m`. -/
def projMap (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hL : Function.Injective L) : C(RP n, RP m) where
  toFun := Projectivization.map L hL
  continuous_toFun := by
    have h : ∀ u : {u : Fin n → ℝ // u ≠ 0}, L u.1 ≠ 0 := fun u h =>
      u.2 (hL (h.trans (map_zero L).symm))
    exact isQuotientMap_mk.continuous_iff.2 (isQuotientMap_mk.continuous.comp
      ((L.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk h))

/-- "`λ` restricts to the tautological line": the class `a` of `ℝP^{m-1}` restricts to the class `a`
of `ℝP^{n-1}` along `[u] ↦ [L u]`. The signs `sign((Lu)_i (Lu)_j)` and `sign(u_k u_l)` differ by the
coboundary of `sign((Lu)_i u_k)`. -/
theorem map_projMap_aRP (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hL : Function.Injective L) :
    H1.map (projMap L hL) (aRP m) = aRP n := by
  have hne : ∀ {u : Fin n → ℝ}, u ≠ 0 → L u ≠ 0 := fun hu h => hu (hL (h.trans (map_zero L).symm))
  have hq : ∀ (u : Fin n → ℝ) (hu : u ≠ 0), qHomeo m (projMap L hL (Projectivization.mk ℝ u hu)) =
      Refl.mk (L u) (hne hu) := fun _ _ => rfl
  have hq' : ∀ (u : Fin n → ℝ) (hu : u ≠ 0), qHomeo n (Projectivization.mk ℝ u hu) =
      Refl.mk u hu := fun _ _ => rfl
  -- `(Lu)_i u_k`, up to the factor `2/uᵀu`
  let b : Fin m × Fin n → RP n → ℝ := fun p x => L (fun j => off (qHomeo n x) j p.2) p.1
  have hb : ∀ p (u : Fin n → ℝ) (hu : u ≠ 0), b p (Projectivization.mk ℝ u hu) =
      2 / (u ⬝ᵥ u) * (L u p.1 * u p.2) := fun p u hu => by
    have h : (fun j => off (Refl.mk u hu) j p.2) = (2 / (u ⬝ᵥ u) * u p.2) • u := by
      funext j; rw [off_mk, Pi.smul_apply, smul_eq_mul]; ring
    change L (fun j => off (Refl.mk u hu) j p.2) p.1 = _
    rw [h, map_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hbc : ∀ p, Continuous (b p) := fun p => (continuous_apply p.1).comp
    (L.continuous_of_finiteDimensional.comp
      (continuous_pi fun j => (continuous_off j p.2).comp (qHomeo n).continuous))
  refine H1.mk_eq_iff.2 ⟨Fin m × Fin n,
    fun p => projMap L hL ⁻¹' (qHomeo m ⁻¹' chart p.1) ∩ qHomeo n ⁻¹' chart p.2, Prod.fst, Prod.snd,
    (((isCover_chart m).preimage (qHomeo m).continuous).preimage (projMap L hL).continuous).inter
      ((isCover_chart n).preimage (qHomeo n).continuous),
    fun _ _ hx => hx.1, fun _ _ hx => hx.2, fun p x => sb (b p x), fun p => ?_, ?_⟩
  · refine continuousOn_sb.comp (hbc p).continuousOn fun x hx => ?_
    induction x using Projectivization.ind with | _ u hu
    have h1 : L u p.1 ≠ 0 := (mk_mem_chart (hne hu) p.1).1 hx.1
    have h2 : u p.2 ≠ 0 := (mk_mem_chart hu p.2).1 hx.2
    change b p _ ≠ 0
    rw [hb]
    exact mul_ne_zero (div_pos two_pos (dot_self_pos hu)).ne' (mul_ne_zero h1 h2)
  · intro p r x hp hr
    induction x using Projectivization.ind with | _ u hu
    have h1 : L u p.1 ≠ 0 := (mk_mem_chart (hne hu) p.1).1 hp.1
    have h2 : u p.2 ≠ 0 := (mk_mem_chart hu p.2).1 hp.2
    have h3 : L u r.1 ≠ 0 := (mk_mem_chart (hne hu) r.1).1 hr.1
    have h4 : u r.2 ≠ 0 := (mk_mem_chart hu r.2).1 hr.2
    have h5 : (0 : ℝ) < 2 / (u ⬝ᵥ u) := div_pos two_pos (dot_self_pos hu)
    change sb (b r _) - sb (b p _) = pivot p.1 r.1 (Refl.mk (L u) (hne hu)) -
      pivot p.2 r.2 (Refl.mk u hu)
    rw [hb, hb, sb_mul h5.ne' (mul_ne_zero h1 h2), sb_mul h5.ne' (mul_ne_zero h3 h4), sb_mul h1 h2,
      sb_mul h3 h4, pivot_mk (hne hu) h1 h3, pivot_mk hu h2 h4]
    generalize sb (L u p.1) = a
    generalize sb (u p.2) = b
    generalize sb (L u r.1) = c
    generalize sb (u r.2) = d
    generalize sb (2 / (u ⬝ᵥ u)) = e
    revert a b c d e; decide

/-! ### Projective subspaces -/

/-- The projective subspace of the lines in `W ⊂ ℝ^m`. For `dim W = 3` it is a linear projective plane
in the sense of the paper. -/
def linesIn (W : Submodule ℝ (Fin m → ℝ)) : Set (RP m) := {p | p.submodule ≤ W}

/-- The inclusion of a projective subspace. -/
def linesInC (W : Submodule ℝ (Fin m → ℝ)) : C(linesIn W, RP m) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A projective subspace of dimension `n - 1` is homeomorphic to `ℝP^{n-1}`, and the class `a`
of `ℝP^{m-1}` restricts to the class `a` of `ℝP^{n-1}`. -/
theorem linesIn_homeo (W : Submodule ℝ (Fin m → ℝ)) (hW : finrank ℝ W = n) :
    ∃ e : RP n ≃ₜ linesIn W,
      H1.map (e : C(RP n, linesIn W)) (H1.map (linesInC W) (aRP m)) = aRP n := by
  let E : (Fin n → ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ (by rw [hW, finrank_fin_fun])
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := W.subtype.comp E.toLinearMap
  have hL : Function.Injective L := Subtype.val_injective.comp E.injective
  have hmem : ∀ p, projMap L hL p ∈ linesIn W := fun p => by
    induction p using Projectivization.ind with | _ u hu
    change (Projectivization.mk ℝ (L u) _).submodule ≤ W
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact (E u).2
  let f : RP n → linesIn W := fun p => ⟨projMap L hL p, hmem p⟩
  have hf : Continuous f := (projMap L hL).continuous.subtype_mk _
  have hbij : Function.Bijective f := by
    refine ⟨fun p r h => Projectivization.map_injective L hL (congrArg Subtype.val h), ?_⟩
    rintro ⟨p, hp⟩
    induction p using Projectivization.ind with | _ v hv
    have hv' : v ∈ W := by
      have h : (Projectivization.mk ℝ v hv).submodule ≤ W := hp
      rwa [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at h
    have h1 : L (E.symm ⟨v, hv'⟩) = v := by simp [L]
    have h2 : E.symm ⟨v, hv'⟩ ≠ 0 := fun h => hv (by rw [← h1, h, map_zero])
    refine ⟨Projectivization.mk ℝ _ h2, Subtype.ext ?_⟩
    change Projectivization.mk ℝ (L _) _ = _
    congr 1
  have : T2Space (RP m) := (qHomeo m).symm.t2Space
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), ?_⟩
  rw [← H1.map_comp]
  exact map_projMap_aRP L hL

/-- For `m ≥ 3` there are linear projective planes in `ℝP^{m-1}`. -/
theorem exists_plane (hm : 3 ≤ m) : ∃ W : Submodule ℝ (Fin m → ℝ), finrank ℝ W = 3 := by
  have h : Function.Injective (Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE hm)) := fun x y h =>
    funext fun i => by
      have := congrFun h (Fin.castLE hm i)
      simpa [(Fin.castLE_injective hm).extend_apply] using this
  exact ⟨LinearMap.range (Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE hm)), by
    rw [LinearMap.finrank_range_of_inj h, finrank_fin_fun]⟩

/-- **Corollary 10.1**, third sentence: the linear projective planes in `ℝP^{m-1}` are examples. Let
`W` be a subspace of `ℝ^m` with `dim W = 3`. The set of the lines in `W` is a closed surface, the class
`a²` of `ℝP^{m-1}` is not zero on it, and it is not orientable. -/
theorem projective_plane (W : Submodule ℝ (Fin m → ℝ)) (hW : finrank ℝ W = 3) :
    IsClosedSurface (linesIn W) ∧ H2.map (linesInC W) (aRP m).sq ≠ 0 ∧
      ¬ IsClosedOrientableSurface (linesIn W) := by
  obtain ⟨e, he⟩ := linesIn_homeo W hW
  have h : H2.map (linesInC W) (aRP m).sq ≠ 0 := fun h => by
    refine sq_aRP_ne_zero_iff.2 le_rfl ?_
    rw [← he, H1.sq_map, H1.sq_map, h, map_zero]
  exact ⟨⟨_, _, _, plane9, ⟨e.symm.trans planeHomeo⟩⟩, h, not_orientable_of_map_sq_ne_zero _ h⟩

/-- The projective plane `ℝP²` is not orientable: it is not homeomorphic to the realization of a
closed oriented triangulated surface. -/
theorem not_isClosedOrientableSurface_RP3 : ¬ IsClosedOrientableSurface (RP 3) :=
  not_orientable_of_map_sq_ne_zero (m := 3) (ContinuousMap.id _) (by
    rw [H2.map_id]; exact sq_aRP_ne_zero_iff.2 le_rfl)

/-- The triangulation `plane9` of the projective plane has no orientation. -/
theorem plane9_not_orientable : ¬ plane9.Orientable := fun h =>
  not_isClosedOrientableSurface_RP3 ⟨_, _, _, plane9, h, ⟨planeHomeo⟩⟩

end

end HouseholderSeam
