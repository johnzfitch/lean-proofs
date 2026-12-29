/-
"The Householder Seam is the Self-Cup of the Tautological Class", Corollary 10.1: classes of degree
one on a cover by simply connected open sets.

`H1.exists_cocycle_on`: if the sets `S j` of an open cover of a locally path connected space are
simply connected or empty, then every class of `H¹(X; A)` is the class of a cocycle on this cover.
No condition on the intersections is needed in degree one. The class is given by a cocycle `c` on
some cover `U`. On `S j` it is a coboundary, `c_{ii'} = b_{ji'} - b_{ji}`, and `b_{ji} - b_{li}`
does not depend on `i`, so it is a cocycle on the sets `S j`.
-/
import HouseholderSeam.CechGroups

namespace HouseholderSeam

open Set Topology

universe u v

variable {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A] [TopologicalSpace A]
  [DiscreteTopology A]

/-- On a set `S` that is simply connected or empty, and locally path connected, a cocycle on a
cover `U` of the whole space is a coboundary on the sets `S ∩ U i`. -/
lemma IsCocycle1.exists_on_simplyConnected {I : Type*} {U : I → Set X} {c : I → I → X → A}
    (hU : IsCover U) (hc : IsCocycle1 U c) {S : Set X} (hS : S.Nonempty → SimplyConnectedSpace S)
    [LocallyPathConnectedSpace S] : ∃ b : I → X → A, (∀ i, ContinuousOn (b i) (S ∩ U i)) ∧
      ∀ i j x, x ∈ S → x ∈ U i → x ∈ U j → b j x - b i x = c i j x := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ _ => 0, fun _ => continuousOn_const, fun _ _ _ hx => hx.elim⟩
  have := hS hne
  obtain ⟨b, hb, h⟩ := (hc.comp continuous_subtype_val (V := fun i => Subtype.val ⁻¹' U i)
    (r := id) fun _ => subset_rfl).isCob1_of_simplyConnected (hU.preimage
      (continuous_subtype_val (p := (· ∈ S))))
  refine ⟨fun i x => if hx : x ∈ S then b i ⟨x, hx⟩ else 0, fun i => ?_, fun i j x hx hi hj => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun x : ↥(S ∩ U i) => b i ⟨x.1, x.2.1⟩ :=
      (hb i).comp_continuous (continuous_subtype_val.subtype_mk fun x : ↥(S ∩ U i) => x.2.1)
        fun x => x.2.2
    refine h1.congr fun x => ?_
    simp [x.2.1]
  · simpa [hx] using h i j ⟨x, hx⟩ hi hj

variable [IsTopologicalAddGroup A]

/-- If the sets of an open cover `S` of a locally path connected space are simply connected or
empty, then every class of degree one is the class of a cocycle on `S`. -/
theorem H1.exists_cocycle_on [LocallyPathConnectedSpace X] {J : Type u} {S : J → Set X}
    (hS : IsCover S) (h : ∀ j, (S j).Nonempty → SimplyConnectedSpace (S j)) (x : H1 X A) :
    ∃ (c : J → J → X → A) (hc : IsCocycle1 S c), H1.mk ⟨J, S, hS, c, hc⟩ = x := by
  induction x using H1.ind with | _ a
  have hl : ∀ j, LocallyPathConnectedSpace (S j) := fun j => (hS.isOpen j).locallyPathConnectedSpace
  have hex := fun j => a.isCocycle.exists_on_simplyConnected a.cover (h j)
  choose b hb hb' using hex
  choose r hr using a.cover.exists_mem
  have key : ∀ j l i x, x ∈ S j → x ∈ S l → x ∈ a.U i →
      b j (r x) x - b l (r x) x = b j i x - b l i x := fun j l i x hj hl hi => by
    have h1 := (hb' j _ _ x hj hi (hr x)).trans (hb' l _ _ x hl hi (hr x)).symm
    rw [sub_eq_sub_iff_add_eq_add] at h1 ⊢
    rw [h1, add_comm]
  have hc : IsCocycle1 S fun j l x => b j (r x) x - b l (r x) x := by
    refine ⟨fun j l x hx => ?_, fun i j l x _ _ _ => sub_add_sub_cancel _ _ _⟩
    refine ContinuousAt.continuousWithinAt ?_
    have ho := (((hS.isOpen j).inter (hS.isOpen l)).inter (a.cover.isOpen (r x))).mem_nhds
      ⟨hx, hr x⟩
    refine ContinuousAt.congr (f := fun y => b j (r x) y - b l (r x) y) ?_ ?_
    · exact (((hb j (r x)).mono fun y hy => ⟨hy.1.1, hy.2⟩).sub
        ((hb l (r x)).mono fun y hy => ⟨hy.1.2, hy.2⟩)).continuousAt ho
    · filter_upwards [ho] with y hy
      exact (key j l (r x) y hy.1.1 hy.1.2 hy.2).symm
  refine ⟨_, hc, H1.mk_eq_iff.2 ⟨J × a.ι, fun p => S p.1 ∩ a.U p.2, Prod.fst, Prod.snd,
    hS.inter a.cover, fun _ _ hx => hx.1, fun _ _ hx => hx.2, fun p x => -b p.1 p.2 x,
    fun p => (hb p.1 p.2).neg, fun p q x hp hq => ?_⟩⟩
  change -b q.1 q.2 x - -b p.1 p.2 x = b p.1 (r x) x - b q.1 (r x) x - a.c p.2 q.2 x
  rw [key p.1 q.1 q.2 x hp.1 hq.1 hq.2, ← hb' p.1 p.2 q.2 x hp.1 hp.2 hq.2]
  abel

end HouseholderSeam
