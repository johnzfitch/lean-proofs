/-
"The Householder Seam is the Self-Cup of the Tautological Class", Corollary 10.1 (Orientable
surfaces), first and second sentence.

Let `Σ` be a closed orientable surface and `f : Σ → ℝP^{m-1}` a continuous map. Then `f^*(a²) = 0`
(`map_sq_aRP_eq_zero`). So a closed surface of reflectors on which the class is not zero is
nonorientable (`not_orientable_of_map_sq_ne_zero`).

The proof follows the paper. The paper takes from Poincaré duality that `H²(Σ; ℤ)` has no torsion.
Here this is proved for the Čech groups (`IsClosedOrientableSurface.isAddTorsionFree_H2`):

* a class of degree one on the realization of a triangulated surface is given by constants on the
  edges, because the open stars of the vertices are simply connected and their intersections are
  connected or empty (`TriSurface.exists_edge_cocycle`);
* on an oriented surface a cocycle modulo `n` on the edges lifts to an integral cocycle
  (`TriSurface.exists_integral_lift`), so `H¹(Σ; ℤ) → H¹(Σ; ℤ/n)` is onto for all `n ≥ 1`;
* this is the same as `H²(Σ; ℤ)` having no torsion (`H2.isAddTorsionFree_iff`).
-/
import HouseholderSeam.StarCover
import HouseholderSeam.SurfaceCocycles
import HouseholderSeam.TorsionLift

namespace HouseholderSeam

open Set Topology

universe u v

namespace TriSurface

variable {V : Type u} [DecidableEq V] [Fintype V] {K : TriSurface V}

/-- The open stars of the vertices cover the realization. -/
lemma isCover_openStar (K : TriSurface V) : IsCover K.openStar :=
  ⟨isOpen_openStar, exists_mem_openStar⟩

/-- Every class of degree one on the realization of a triangulated surface is given by a cocycle on
the edges: on the intersection of the open stars of `v` and `w` it is the constant `k v w`. -/
theorem exists_edge_cocycle {A : Type v} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [IsTopologicalAddGroup A] (x : H1 K.space A) :
    ∃ k : V → V → A, (∀ t ∈ K.tri, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, k u v + k v w = k u w) ∧
      ∃ hk : IsCocycle1 K.openStar fun u v _ => k u v,
        H1.mk ⟨V, K.openStar, K.isCover_openStar, _, hk⟩ = x := by
  classical
  obtain ⟨c, hc, rfl⟩ :=
    H1.exists_cocycle_on K.isCover_openStar (fun _ => simplyConnected_openStar) x
  let k : V → V → A := fun u v =>
    if h : (K.openStar u ∩ K.openStar v).Nonempty then c u v h.some else 0
  have hkc : ∀ u v x, x ∈ K.openStar u → x ∈ K.openStar v → k u v = c u v x :=
    fun u v x hu hv => by
      have h : (K.openStar u ∩ K.openStar v).Nonempty := ⟨x, hu, hv⟩
      rw [show k u v = _ from dite_eq_left h]
      exact (isPreconnected_inter_openStar u v).constant (hc.cont u v) h.some_mem ⟨hu, hv⟩
  refine ⟨k, fun t ht u hu v hv w hw => ?_, ⟨fun _ _ => continuousOn_const,
    fun u v w x hu hv hw => ?_⟩, ?_⟩
  · obtain ⟨hy, hy'⟩ := bary_mem_star (K := K) ⟨u, hu⟩ ht subset_rfl
    have h : ∀ v ∈ t, (⟨bary t, hy⟩ : K.space) ∈ K.openStar v := hy'
    rw [hkc _ _ _ (h u hu) (h v hv), hkc _ _ _ (h v hv) (h w hw), hkc _ _ _ (h u hu) (h w hw)]
    exact hc.add u v w _ (h u hu) (h v hv) (h w hw)
  · rw [hkc _ _ _ hu hv, hkc _ _ _ hv hw, hkc _ _ _ hu hw]
    exact hc.add u v w x hu hv hw
  · exact H1.mk_eq_iff.2 (Cocycle1.Rel.of_eq id id K.isCover_openStar (fun _ => subset_rfl)
      (fun _ => subset_rfl) fun u v x hu hv => hkc u v x hu hv)

/-- On a closed oriented triangulated surface every class of degree one with values in `ℤ/n` comes
from a class with values in `ℤ`. -/
theorem mod_surjective (hK : K.Orientable) (n : ℕ) [NeZero n] :
    Function.Surjective (H1.mod n : H1 K.space ℤ → H1 K.space (ZMod n)) := by
  intro x
  obtain ⟨k, hk, hk', rfl⟩ := K.exists_edge_cocycle x
  obtain ⟨l, hl, hl'⟩ := exists_integral_lift hK hk
  refine ⟨H1.mk ⟨V, K.openStar, K.isCover_openStar, fun u v _ => l u v,
    fun _ _ => continuousOn_const, fun u v w x hu hv hw => ?_⟩, ?_⟩
  · obtain ⟨t, ht, h⟩ := exists_tri x
    exact hl t ht u (h u hu) v (h v hv) w (h w hw)
  · refine H1.mk_eq_iff.2 (Cocycle1.Rel.of_eq id id K.isCover_openStar (fun _ => subset_rfl)
      (fun _ => subset_rfl) fun u v x hu hv => ?_)
    obtain ⟨t, ht, h⟩ := exists_tri x
    exact hl' t ht u (h u hu) v (h v hv)

/-- **Corollary 10.1**, the group `H²(Σ; ℤ)` has no torsion, for the realization of a closed
oriented triangulated surface. -/
theorem isAddTorsionFree_H2 (hK : K.Orientable) : IsAddTorsionFree (H2 K.space ℤ) :=
  H2.isAddTorsionFree_iff.2 fun n hn => by
    have : NeZero n := ⟨hn⟩
    exact mod_surjective hK n

end TriSurface

/-- **Corollary 10.1**, the group `H²(Σ; ℤ)` has no torsion, for every closed orientable
surface `Σ`. -/
theorem IsClosedOrientableSurface.isAddTorsionFree_H2 {X : Type u} [TopologicalSpace X]
    (hX : IsClosedOrientableSurface X) : IsAddTorsionFree (H2 X ℤ) := by
  obtain ⟨V, _, _, K, hK, ⟨e⟩⟩ := hX
  have := TriSurface.isAddTorsionFree_H2 hK
  refine ⟨fun n hn x y _ hxy => (H2.map_homeo_bijective e.symm).1 ?_⟩
  refine IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) ?_
  rw [← map_nsmul, ← map_nsmul, hxy]

section Reflectors

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- **Corollary 10.1**, first sentence. Let `Σ` be a closed orientable surface and
`f : Σ → ℝP^{m-1}` a continuous map. Then `f^*(a²) = 0`. The proof is the one in the paper:
`H²(Σ; ℤ)` has no torsion, so `f^*a` comes from a class with values in `ℤ`, it lifts to `ℤ/4`, and
`f^*(a²) = (f^*a)² = β(f^*a) = 0`. -/
theorem map_sq_aRP_eq_zero (hX : IsClosedOrientableSurface X) (f : C(X, RP m)) :
    H2.map f (aRP m).sq = 0 :=
  have := hX.isAddTorsionFree_H2
  map_sq_aRP_of_torsionFree f

/-- **Corollary 10.1**, first sentence, for a map to the space of reflectors. -/
theorem map_sq_aClass_eq_zero (hX : IsClosedOrientableSurface X) (f : C(X, Refl m)) :
    H2.map f (aClass m).sq = 0 := by
  have h := map_sq_aRP_eq_zero hX (((qHomeo m).symm : C(Refl m, RP m)).comp f)
  rwa [H2.map_comp, aRP, ← H1.sq_map, ← H1.map_comp, (qHomeo m).toContinuousMap_comp_symm,
    H1.map_id] at h

/-- **Corollary 10.1**, second sentence: a closed surface `X` of reflectors on which the class `a²`
is not zero is nonorientable, that is, it is not homeomorphic to a closed oriented triangulated
surface. The surface is given by a map `f : X → ℝP^{m-1}`. The statement holds for every
space `X`. -/
theorem not_orientable_of_map_sq_ne_zero (f : C(X, RP m)) (h : H2.map f (aRP m).sq ≠ 0) :
    ¬ IsClosedOrientableSurface X :=
  fun hX => h (map_sq_aRP_eq_zero hX f)

/-- **Corollary 10.1**, second sentence, for a map to the space of reflectors. -/
theorem not_orientable_of_map_sq_aClass_ne_zero (f : C(X, Refl m))
    (h : H2.map f (aClass m).sq ≠ 0) : ¬ IsClosedOrientableSurface X :=
  fun hX => h (map_sq_aClass_eq_zero hX f)

/-- **Corollary 10.1**, second sentence, for a triangulated surface `K`: if the class `a²` is not
zero on the surface of reflectors `f : |K| → Refl m`, then `K` has no orientation. -/
theorem TriSurface.not_orientable_of_map_sq_ne_zero {V : Type} [DecidableEq V] [Fintype V]
    {K : TriSurface V} (f : C(K.space, Refl m)) (h : H2.map f (aClass m).sq ≠ 0) :
    ¬ K.Orientable :=
  fun hK => not_orientable_of_map_sq_aClass_ne_zero f h ⟨V, _, _, K, hK, ⟨Homeomorph.refl _⟩⟩

end Reflectors

end HouseholderSeam
