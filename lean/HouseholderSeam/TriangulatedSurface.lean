/-
"The Householder Seam is the Self-Cup of the Tautological Class", Corollary 10.1: closed surfaces,
closed orientable surfaces and their open stars.

Mathlib has no surfaces with an orientation. Every closed surface has a finite triangulation (Radó),
and it is orientable iff the triangles have coherent cyclic orders. These two classical facts are
not proved here. The file takes the triangulated surface as the definition.

* `TriSurface V` is a closed triangulated surface with vertices in the set `V`: a finite set of
  triangles such that every edge lies in exactly two triangles and the link of every vertex is
  connected. For a finite set `V`, `TriSurface.space` is its geometric realization in `ℝ^V`.
* `TriSurface.Orientation` is a choice of a cyclic order for each triangle such that two triangles
  with a common edge induce opposite directions on it.
* `IsClosedSurface X` and `IsClosedOrientableSurface X` say that the space `X` is homeomorphic to
  the realization of such a surface. The surface need not be connected.
* `TriSurface.simplyConnected_openStar`, `TriSurface.isPreconnected_inter_openStar`: the open stars
  of the vertices are simply connected, and the intersection of two of them is connected or empty.

The sphere, the torus and the projective plane are treated in `SurfaceExamples.lean`.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace HouseholderSeam

open Set Topology Finset

universe u

/-! ### Triangulated surfaces and orientations -/

section Definitions

variable {V : Type u} [DecidableEq V]

/-- A closed triangulated surface with vertices in the set `V`: a finite set of triangles, which are
sets of three vertices, such that every edge of a triangle lies in exactly two triangles and the
link of every vertex is connected. The edges of the link of `v` are the pairs `{a, b}` for which
`{v, a, b}` is a triangle. By the condition on the edges every vertex of the link lies in exactly
two of its edges (`TriSurface.exists_other`), so the link is one circle. An element of `V` that lies
in no triangle does not belong to the surface. -/
structure TriSurface (V : Type u) [DecidableEq V] where
  /-- the triangles -/
  tri : Finset (Finset V)
  card_eq : ∀ t ∈ tri, #t = 3
  edge : ∀ t ∈ tri, ∀ e ∈ t.powersetCard 2, #{t' ∈ tri | e ⊆ t'} = 2
  link : ∀ v a b, (∃ c, {v, a, c} ∈ tri) → (∃ c, {v, b, c} ∈ tri) →
    Relation.ReflTransGen (fun a b => {v, a, b} ∈ tri) a b

namespace TriSurface

/-- An orientation of a triangulated surface. `pos u v w` says that `u, v, w` is a positive order of
the vertices of a triangle. Each triangle has one of its two cyclic orders, and the orders of two
triangles `{u, v, w}` and `{u, v, z}` with the common edge `{u, v}` induce opposite directions on
this edge. -/
structure Orientation (K : TriSurface V) where
  /-- the positive orders -/
  pos : V → V → V → Prop
  mem : ∀ u v w, pos u v w → {u, v, w} ∈ K.tri
  rot : ∀ u v w, pos u v w → pos v w u
  swap : ∀ u v w, {u, v, w} ∈ K.tri → (pos v u w ↔ ¬ pos u v w)
  opposite : ∀ u v w z, {u, v, w} ∈ K.tri → {u, v, z} ∈ K.tri → w ≠ z → pos u v w → pos v u z

/-- A triangulated surface is orientable if it has an orientation. -/
def Orientable (K : TriSurface V) : Prop := Nonempty K.Orientation

variable {K : TriSurface V}

/-- The vertices of a triangle are distinct. -/
lemma ne_of_mem {u v w : V} (h : {u, v, w} ∈ K.tri) : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  have h1 := K.card_eq _ h
  have h2 : ∀ a b : V, #({a, b} : Finset V) ≠ 3 := fun a b => by
    have := card_le_two (a := a) (b := b); omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [Finset.insert_eq_of_mem (by simp)] at h1; exact h2 _ _ h1
  · rw [Finset.insert_comm, Finset.insert_eq_of_mem (a := u) (by simp)] at h1; exact h2 _ _ h1
  · rw [Finset.insert_eq_of_mem (a := v) (by simp)] at h1; exact h2 _ _ h1

lemma eq_of_mem {t : Finset V} (ht : t ∈ K.tri) {u v w : V} (hu : u ∈ t) (hv : v ∈ t) (hw : w ∈ t)
    (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) : {u, v, w} = t := by
  refine eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hu, hv, hw]) ?_
  rw [K.card_eq t ht, card_eq_three.2 ⟨u, v, w, h1, h2, h3, rfl⟩]

/-- An edge `{u, v}` of a triangle `{u, v, w}` lies in exactly one other triangle `{u, v, z}`. In
the link of `u` this means that the vertex `v` has exactly the two neighbours `w` and `z`. -/
lemma exists_other {u v w : V} (h : {u, v, w} ∈ K.tri) :
    ∃ z, z ≠ w ∧ ∀ y, {u, v, y} ∈ K.tri ↔ y = w ∨ y = z := by
  obtain ⟨h1, h2, h3⟩ := ne_of_mem h
  have h4 := K.edge _ h {u, v} (mem_powersetCard.2 ⟨by simp, card_pair h1⟩)
  obtain ⟨t, ht, hne⟩ := exists_mem_ne (by rw [h4]; exact one_lt_two) ({u, v, w} : Finset V)
  obtain ⟨hs, hts⟩ := mem_filter.1 ht
  obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card (s := {u, v}) (t := t)
    (by rw [K.card_eq t hs, card_pair h1]; norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
  have he := eq_of_mem hs (hts (by simp)) (hts (by simp)) hz h1 (Ne.symm hz'.1) (Ne.symm hz'.2)
  have hinj : ∀ a b, a ≠ u → a ≠ v → ({u, v, a} : Finset V) = {u, v, b} → a = b :=
    fun a b hu hv hab => by
      have h5 : a ∈ ({u, v, b} : Finset V) := by rw [← hab]; simp
      simpa [hu, hv] using h5
  refine ⟨z, by rintro rfl; exact hne he.symm, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · obtain ⟨-, h5, h6⟩ := ne_of_mem hy
    by_contra! hyz
    have h7 : ({{u, v, w}, {u, v, z}, {u, v, y}} : Finset (Finset V)) ⊆
        {t' ∈ K.tri | {u, v} ⊆ t'} := by
      intro t' ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl
      · exact mem_filter.2 ⟨h, by simp⟩
      · rw [he]; exact ht
      · exact mem_filter.2 ⟨hy, by simp⟩
    have h8 := Finset.card_le_card h7
    rw [h4, card_eq_three.2 ⟨_, _, _, fun e => hne (he.symm.trans e.symm),
      fun e => hyz.1 (hinj y w h5.symm h6.symm e.symm),
      fun e => hyz.2 (hinj y z h5.symm h6.symm e.symm), rfl⟩] at h8
    omega
  · rintro (rfl | rfl)
    · exact h
    · rw [he]; exact hs

/-- A directed edge is the first edge of the positive order of at most one triangle. -/
lemma Orientation.unique (o : K.Orientation) {u v w z : V} (h : o.pos u v w) (h' : o.pos u v z) :
    w = z := by
  by_contra hne
  exact (o.swap u v z (o.mem _ _ _ h')).1
    (o.opposite u v w z (o.mem _ _ _ h) (o.mem _ _ _ h') hne h) h'

/-- If the directed edge `(u, v)` belongs to the positive order of a triangle, then so does
`(v, u)`. -/
lemma Orientation.exists_opposite (o : K.Orientation) {u v w : V} (h : o.pos u v w) :
    ∃ z, o.pos v u z := by
  obtain ⟨z, hz, h1⟩ := exists_other (o.mem _ _ _ h)
  exact ⟨z, o.opposite u v w z (o.mem _ _ _ h) ((h1 z).2 (Or.inr rfl)) hz.symm h⟩

/-- The link of `v` is connected if its vertices are the values of a cyclic sequence `c` in which
neighbours are joined by an edge of the link. -/
lemma link_of_cycle {tri : Finset (Finset V)} {v : V} {n : ℕ} (c : Fin (n + 1) → V)
    (h : ∀ i, {v, c i, c (i + 1)} ∈ tri) (h' : ∀ a b, {v, a, b} ∈ tri → ∃ i, c i = a) (a b : V)
    (ha : ∃ z, {v, a, z} ∈ tri) (hb : ∃ z, {v, b, z} ∈ tri) :
    Relation.ReflTransGen (fun a b => {v, a, b} ∈ tri) a b := by
  obtain ⟨z, ha⟩ := ha
  obtain ⟨z', hb⟩ := hb
  obtain ⟨i, rfl⟩ := h' _ _ ha
  obtain ⟨j, rfl⟩ := h' _ _ hb
  have key : ∀ k : ℕ, Relation.ReflTransGen (fun a b => {v, a, b} ∈ tri) (c i)
      (c (i + Fin.ofNat (n + 1) k)) := fun k => by
    induction k with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail ?_
      have := h (i + Fin.ofNat (n + 1) k)
      have h1 : Fin.ofNat (n + 1) (k + 1) = Fin.ofNat (n + 1) k + 1 := by
        ext; simp [Fin.val_add]
      rwa [add_assoc, ← h1] at this
  have := key (j - i : Fin (n + 1)).val
  have h1 : Fin.ofNat (n + 1) (j - i : Fin (n + 1)).val = j - i := by
    ext; simp
  rwa [h1, add_sub_cancel] at this

end TriSurface

end Definitions

/-! ### The geometric realization -/

section Realization

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The geometric realization of a triangulated surface: the points of the standard simplex in `ℝ^V`
whose coordinates vanish outside the vertices of some triangle. -/
def TriSurface.space (K : TriSurface V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ t ∈ K.tri, ∀ v, x v ≠ 0 → v ∈ t}

/-- A closed surface: a space that is homeomorphic to the realization of a closed triangulated
surface. These are exactly the compact surfaces without boundary: the realization is a surface by
the conditions on the edges and the links, and every compact surface without boundary has a finite
triangulation by the theorem of Radó. Neither is proved here. The surface need not be connected, and
it may be empty. -/
def IsClosedSurface (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (V : Type u) (_ : DecidableEq V) (_ : Fintype V) (K : TriSurface V), Nonempty (X ≃ₜ K.space)

/-- A closed orientable surface: a space that is homeomorphic to the realization of a closed
triangulated surface with an orientation. So `¬ IsClosedOrientableSurface X` says that no
triangulation of `X` has an orientation. That this is the orientability of a manifold in terms of
charts is classical and is not proved here. -/
def IsClosedOrientableSurface (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (V : Type u) (_ : DecidableEq V) (_ : Fintype V) (K : TriSurface V),
    K.Orientable ∧ Nonempty (X ≃ₜ K.space)

namespace TriSurface

variable {K : TriSurface V}

/-- The realization is compact. It is a Hausdorff space as a subspace of `ℝ^V`. -/
instance : CompactSpace K.space := by
  have h : K.space = {x | ∀ v, 0 ≤ x v} ∩ ({x | ∑ v, x v = 1} ∩
      ⋃ t ∈ K.tri, {x | ∀ v, v ∉ t → x v = 0}) := by
    ext x
    simp only [space, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun t =>
      and_congr_right fun _ => forall_congr' fun v => not_imp_comm
  have hc : IsClosed K.space := by
    rw [h]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    · exact isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
    · refine K.tri.finite_toSet.isClosed_biUnion fun t _ => ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
  refine isCompact_iff_compactSpace.1 ((isCompact_Icc (a := (0 : V → ℝ))
    (b := 1)).of_isClosed_subset hc fun x hx => ⟨hx.1, fun v => ?_⟩)
  rw [Pi.one_apply, ← hx.2.1]
  exact single_le_sum (fun v _ => hx.1 v) (Finset.mem_univ v)

/-- If all vertices with `x v ≠ 0` occur in the point `y` of the realization, then the segment from
`x` to `y` is contained in the realization. -/
lemma segment_mem {x y : V → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ∑ v, x v = 1) (hy : y ∈ K.space)
    (h : ∀ v, x v ≠ 0 → y v ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ K.space := by
  obtain ⟨h0', h1', t, ht, h'⟩ := hy
  refine ⟨fun v => add_nonneg (mul_nonneg ha (h0 v)) (mul_nonneg hb (h0' v)), ?_, t, ht,
    fun v hv => h' v fun hy => hv ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, h1, h1',
      mul_one, hab]
  · have hx : x v = 0 := by_contra fun hx => h v hx hy
    simp [hx, hy]

/-- The realization is locally path connected: a small ball about `x` is star-shaped with the
centre `x`. -/
instance : LocallyPathConnectedSpace K.space := by
  refine LocallyPathConnectedSpace.of_bases (p := fun x ε => 0 < ε ∧ ∀ v, x.1 v ≠ 0 → ε ≤ x.1 v)
    (s := fun x ε => Metric.ball x ε) (fun x => ?_) fun x ε hε => ?_
  · refine Metric.nhds_basis_ball.restrict fun ε hε => ?_
    have h : ∃ δ : ℝ, 0 < δ ∧ ∀ v, x.1 v ≠ 0 → δ ≤ x.1 v := by
      rcases (univ.filter fun v => x.1 v ≠ 0).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun v hv =>
          absurd (filter_eq_empty_iff.1 h (Finset.mem_univ v)) (not_not.2 hv)⟩
      · refine ⟨(univ.filter fun v => x.1 v ≠ 0).inf' h x.1, (lt_inf'_iff _).2 fun v hv => ?_,
          fun v hv => inf'_le _ (by simp [hv])⟩
        exact lt_of_le_of_ne (x.2.1 v) (Ne.symm (by simpa using hv))
    obtain ⟨δ, hδ, h⟩ := h
    exact ⟨min ε δ, lt_min hε hδ, fun v hv => (min_le_right _ _).trans (h v hv),
      Metric.ball_subset_ball (min_le_left _ _)⟩
  · have h : StarConvex ℝ x.1 {y | y ∈ K.space ∧ dist y x.1 < ε} := by
      rintro y ⟨hy, hd⟩ a b ha hb hab
      refine ⟨segment_mem x.2.1 x.2.2.1 hy (fun v hv h0 => ?_) ha hb hab, ?_⟩
      · have h1 := (dist_le_pi_dist y x.1 v).trans_lt hd
        rw [h0, Real.dist_eq, zero_sub, abs_neg] at h1
        exact absurd (hε.2 v hv) (not_le.2 ((le_abs_self _).trans_lt h1))
      · exact (convex_ball x.1 ε).starConvex (Metric.mem_ball_self hε.1) hd ha hb hab
    refine IsInducing.subtypeVal.isPathConnected_iff.2 ?_
    convert h.isPathConnected ⟨x.2, by rw [dist_self]; exact hε.1⟩ using 1
    ext y
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩

/-! ### Open stars -/

/-- The open star of a set `s` of vertices, as a subset of `ℝ^V`: the points of the realization
whose coordinates at the vertices of `s` are positive. -/
def star (K : TriSurface V) (s : Finset V) : Set (V → ℝ) := {x ∈ K.space | ∀ v ∈ s, 0 < x v}

/-- The barycentre of a set of vertices. -/
noncomputable def bary (s : Finset V) (v : V) : ℝ := if v ∈ s then (#s : ℝ)⁻¹ else 0

omit [Fintype V] in
lemma bary_nonneg (s : Finset V) (v : V) : 0 ≤ bary s v := by
  unfold bary; split_ifs <;> positivity

lemma sum_bary {s : Finset V} (hs : s.Nonempty) : ∑ v, bary s v = 1 := by
  simp only [bary, sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hs.card_ne_zero)

omit [Fintype V] in
lemma bary_pos_iff {s : Finset V} {v : V} : 0 < bary s v ↔ v ∈ s := by
  unfold bary
  split_ifs with hv
  · exact iff_of_true (inv_pos.2 (Nat.cast_pos.2 (card_pos.2 ⟨v, hv⟩))) hv
  · exact iff_of_false (lt_irrefl _) hv

omit [Fintype V] in
lemma bary_ne_zero {s : Finset V} {v : V} (h : bary s v ≠ 0) : v ∈ s :=
  bary_pos_iff.1 ((bary_nonneg s v).lt_of_ne' h)

/-- The barycentre of a set of vertices of a triangle is a point of the open star of this set. -/
lemma bary_mem_star {s t : Finset V} (hs : s.Nonempty) (ht : t ∈ K.tri) (h : s ⊆ t) :
    bary s ∈ K.star s :=
  ⟨⟨bary_nonneg s, sum_bary hs, t, ht, fun _ hv => h (bary_ne_zero hv)⟩, fun _ => bary_pos_iff.2⟩

/-- The open star of `s` is star-shaped with the barycentre of `s` as the centre. -/
lemma starConvex_star {s : Finset V} (hs : s.Nonempty) : StarConvex ℝ (bary s) (K.star s) := by
  rintro y ⟨hy, h⟩ a b ha hb hab
  refine ⟨segment_mem (bary_nonneg s) (sum_bary hs) hy (fun v hv => (h v (bary_ne_zero hv)).ne')
    ha hb hab, fun v hv => ?_⟩
  have h1 := bary_pos_iff.2 hv
  have h2 := h v hv
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha
  · rw [show b = 1 by linarith]; linarith
  · have := mul_pos ha h1
    have := mul_nonneg hb h2.le
    linarith

/-- The open star of a vertex as a subset of the realization. -/
def openStar (K : TriSurface V) (v : V) : Set K.space := {x | 0 < x.1 v}

lemma isOpen_openStar (v : V) : IsOpen (K.openStar v) :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

/-- Every point of the realization has a positive coordinate. -/
lemma exists_mem_openStar (x : K.space) : ∃ v, x ∈ K.openStar v := by
  by_contra h
  have h1 : ∀ v, x.1 v = 0 := fun v => le_antisymm
    (not_lt.1 fun hv => h ⟨v, hv⟩) (x.2.1 v)
  have h2 := x.2.2.1
  rw [sum_eq_zero fun v _ => h1 v] at h2
  exact zero_ne_one h2

/-- The vertices whose open stars contain the point `x` belong to one triangle. -/
lemma exists_tri (x : K.space) : ∃ t ∈ K.tri, ∀ v, x ∈ K.openStar v → v ∈ t := by
  obtain ⟨t, ht, h⟩ := x.2.2.2
  exact ⟨t, ht, fun v hv => h v (ne_of_gt hv)⟩

lemma image_openStar (v : V) : Subtype.val '' K.openStar v = K.star {v} := by
  ext y
  simp only [star, Finset.mem_singleton, forall_eq]
  exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩

lemma image_inter_openStar (v w : V) :
    Subtype.val '' (K.openStar v ∩ K.openStar w) = K.star {v, w} := by
  ext y
  simp only [star, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩

/-- The open star of a vertex of a triangle is contractible, so it is simply connected. -/
lemma simplyConnected_openStar {v : V} (hv : (K.openStar v).Nonempty) :
    SimplyConnectedSpace (K.openStar v) := by
  have h : (K.star {v}).Nonempty := by rw [← image_openStar]; exact hv.image _
  have h1 : ContractibleSpace (K.star {v}) :=
    (starConvex_star (singleton_nonempty v)).contractibleSpace h
  have e : K.openStar v ≃ₜ K.star {v} :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (.setCongr (image_openStar v))
  have := e.contractibleSpace
  infer_instance

/-- The intersection of two open stars is the open star of an edge or of a vertex, or it is empty.
It is connected or empty. -/
lemma isPreconnected_inter_openStar (v w : V) :
    IsPreconnected (K.openStar v ∩ K.openStar w) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_inter_openStar]
  rcases (K.star {v, w}).eq_empty_or_nonempty with h | h
  · rw [h]; exact isPreconnected_empty
  · have hs := starConvex_star (K := K) (insert_nonempty v {w})
    exact (hs.isPathConnected (hs.mem h)).isConnected.isPreconnected

end TriSurface

end Realization

end HouseholderSeam
