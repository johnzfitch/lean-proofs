/-
"Identity-Protected Recency Transport", Remark 4.1: the grading on the traceless part `V` of the
Albert algebra, which is the carrier, of dimension 26.

* `V` is the direct sum of the traceless parts `J_g°` of the `J_g`, and `26 = 5 + 7 · 3`.
* The cubic form of the selection rule is invariant under `F₄`.
* No `J_g°` is mapped into itself by all of `F₄`, because `V` is irreducible. So the bit charge `g`
  is not an `F₄`-charge.

The group `F₄` is the group of the automorphisms of the Albert algebra, and its irreducibility on
`V` is proved in `WeightFourDatum`. The statements of the remark about fields are not formalized.
-/
import RecencyTransport.AlbertGrading
import WeightFourDatum.Channels
import WeightFourDatum.Irreducible

namespace RecencyTransport
open Module
open WeightFourDatum (Albert F4 V)
open WeightFourDatum.Albert (tr norm3)

/-- The trace of `Q_g x` is the trace of `x` for `g = 0`, and zero otherwise. -/
lemma tr_grQ (g : Bit3) (x : Albert) : tr (grQ g x) = if g = 0 then tr x else 0 := by
  rw [WeightFourDatum.Albert.tr_apply, WeightFourDatum.Albert.tr_apply]
  simp only [grQ_d]
  split_ifs <;> simp

/-- The projector `Q_g` on the traceless part `V`. -/
noncomputable def grV (g : Bit3) : V →ₗ[ℝ] V := (grQ g).restrict fun x hx => by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [tr_grQ, hx, ite_self]

lemma coe_grV (g : Bit3) (x : V) : (grV g x : Albert) = grQ g x := rfl

/-- `J_g°`: the traceless elements of degree `g`. -/
noncomputable def Jo (g : Bit3) : Submodule ℝ V := (J g).comap V.subtype

lemma mem_Jo {g : Bit3} {x : V} : x ∈ Jo g ↔ (x : Albert) ∈ J g := Iff.rfl

lemma mem_Jo_iff {g : Bit3} {x : V} : x ∈ Jo g ↔ grV g x = x := by
  rw [mem_Jo, mem_J_iff, ← coe_grV, Subtype.coe_inj]

lemma grV_of_mem {g h : Bit3} {x : V} (hx : x ∈ Jo h) : grV g x = if g = h then x else 0 := by
  refine Subtype.ext ?_
  rw [coe_grV, grQ_of_mem (mem_Jo.1 hx)]
  split_ifs <;> rfl

lemma sum_grV (x : V) : ∑ g, grV g x = x := Subtype.ext <| by
  rw [AddSubmonoidClass.coe_finsetSum]
  exact sum_grQ (x : Albert)

/-- **Remark 4.1**: `26 = ⨁ J_g°`. The `Q_g` restrict to `V`, and there they are projectors with
`Q_g Q_h = 0` for `g ≠ h` and `∑ Q_g = 1`. The range of `Q_g` is `J_g°`, and `V` is the direct sum
of the `J_g°`. -/
theorem carrier_grading :
    (∀ g h, grV g ∘ₗ grV h = if g = h then grV g else 0) ∧ ∑ g, grV g = LinearMap.id ∧
      (∀ g, LinearMap.range (grV g) = Jo g) ∧ DirectSum.IsInternal Jo := by
  have hm : ∀ g x, grV g x ∈ Jo g := fun g x => grQ_mem g (x : Albert)
  refine ⟨fun g h => LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, fun g => ?_, ?_⟩
  · rw [LinearMap.comp_apply, grV_of_mem (hm h x)]
    split_ifs with h1
    · rw [h1]
    · rfl
  · rw [LinearMap.sum_apply, sum_grV]; rfl
  · exact le_antisymm (by rintro _ ⟨x, rfl⟩; exact hm g x) fun x hx => ⟨x, mem_Jo_iff.1 hx⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.2 fun g => ?_, eq_top_iff.2 fun x _ => ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      have h1 : ⨆ h, ⨆ _ : h ≠ g, Jo h ≤ LinearMap.ker (grV g) :=
        iSup₂_le fun h hh y hy => by
          rw [LinearMap.mem_ker, grV_of_mem hy, ite_eq_right hh.symm]
      rw [← mem_Jo_iff.1 hx]; exact h1 hx'
    · rw [← sum_grV x]
      exact sum_mem fun g _ => Submodule.mem_iSup_of_mem g (hm g x)

/-- The dimensions of the `J_g°`: `26 = 5 + 7 · 3`. -/
theorem finrank_Jo (g : Bit3) : finrank ℝ (Jo g) = if g = 0 then 5 else 3 := by
  have e : finrank ℝ (Jo g) = finrank ℝ (LinearMap.ker (tr.domRestrict (J g))) :=
    LinearEquiv.finrank_eq
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        invFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have h1 := LinearMap.finrank_range_add_finrank_ker (tr.domRestrict (J g))
  rw [← e, finrank_J] at h1
  split_ifs at h1 ⊢ with hg
  · subst hg
    have h2 : LinearMap.range (tr.domRestrict (J 0)) = ⊤ := by
      rw [LinearMap.range_eq_top]
      refine LinearMap.surjective fun h => ?_
      have h3 : (1 : Albert) ∈ J 0 := ⟨fun h => absurd rfl h, fun i => octDeg_zero 0⟩
      have h4 := LinearMap.congr_fun h ⟨1, h3⟩
      rw [LinearMap.domRestrict_apply, WeightFourDatum.Albert.tr_one, LinearMap.zero_apply] at h4
      norm_num at h4
    rw [h2, finrank_top, finrank_self] at h1
    omega
  · have h2 : tr.domRestrict (J g) = 0 := LinearMap.ext fun x => tr_J hg x.2
    rw [h2, LinearMap.range_zero, finrank_bot] at h1
    omega

/-- **Remark 4.1**: the cubic form `d` of Corollary 4.2 is invariant under `F₄`. -/
theorem cub_F4 (g : F4) (x y z : Albert) : cub (g.1 x) (g.1 y) (g.1 z) = cub x y z := by
  simp only [cub_eq, ← F4.map_mul, F4.tr_map, F4.inner_map]

/-- **Remark 4.1**: the grading is not a decomposition under `F₄`. For every `h` some element of
`F₄` maps some vector of `J_h°` to a vector that is not in `J_h°`. -/
theorem grading_not_invariant (h : Bit3) : ∃ (g : F4) (v : V), v ∈ Jo h ∧ F4.onV g v ∉ Jo h := by
  by_contra! h1
  have h2 := WeightFourDatum.irreducible_V
  have h3 := finrank_Jo h
  rcases h2.eq_bot_or_eq_top ⟨Jo h, fun g v hv => h1 g v hv⟩ with h4 | h4
  · have h5 : Jo h = ⊥ := congrArg Subrepresentation.toSubmodule h4
    rw [h5, finrank_bot] at h3
    split_ifs at h3
  · have h5 : Jo h = ⊤ := congrArg Subrepresentation.toSubmodule h4
    rw [h5, finrank_top, WeightFourDatum.finrank_V] at h3
    split_ifs at h3 <;> omega

end RecencyTransport
