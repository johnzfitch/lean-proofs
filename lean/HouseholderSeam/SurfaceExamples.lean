/-
"The Householder Seam is the Self-Cup of the Tautological Class", Corollary 10.1: three closed
triangulated surfaces.

* `tetrahedron`: the boundary of the tetrahedron, a sphere, is orientable.
* `torus7`: the torus with seven vertices is orientable.
* `plane9`: a triangulation of the projective plane with nine vertices. `PlaneTriangulation.lean`
  proves that its realization is homeomorphic to `ℝP²`, and `ProjectivePlanes.lean` that it is not
  orientable.

The conditions in the definitions of `TriSurface` and `TriSurface.Orientation` are finite and are
checked by computation.
-/
import HouseholderSeam.TriangulatedSurface

namespace HouseholderSeam

open Finset

/-- The number of edges of a triangulated surface. -/
def TriSurface.edges {V : Type*} [DecidableEq V] [Fintype V] (K : TriSurface V) : ℕ :=
  #{e ∈ univ.powersetCard 2 | ∃ t ∈ K.tri, e ⊆ t}

/-- The boundary of the tetrahedron: four vertices, and all four triples of them are triangles. -/
def tetrahedron : TriSurface (Fin 4) where
  tri := univ.powersetCard 3
  card_eq := by decide +kernel
  edge := by decide +kernel
  link v := TriSurface.link_of_cycle (n := 2) (fun i => v.succAbove i) (by revert v; decide +kernel)
    (by revert v; decide +kernel)

/-- The boundary of the tetrahedron is orientable. The order `u, v, w` is positive if the
permutation `u, v, w, x` of `0, 1, 2, 3`, where `x` is the fourth vertex, is even. -/
theorem tetrahedron_orientable : tetrahedron.Orientable :=
  ⟨{pos := fun u v w => ((v : ℤ) - u) * (w - u) * (w - v) * (-1) ^ (u + v + w : ℕ) < 0
    mem := by decide +kernel
    rot := by decide +kernel
    swap := by decide +kernel
    opposite := by decide +kernel }⟩

/-- The boundary of the tetrahedron has the Euler number `4 - 6 + 4 = 2`. -/
theorem tetrahedron_counts : Fintype.card (Fin 4) = 4 ∧ tetrahedron.edges = 6 ∧
    #tetrahedron.tri = 4 := by decide +kernel

/-- The torus with seven vertices: the triangles are `{i, i + 1, i + 3}` and `{i, i + 2, i + 3}`
modulo `7`. The link of `v` is the hexagon `v + 1, v + 3, v + 2, v + 6, v + 4, v + 5`. -/
def torus7 : TriSurface (Fin 7) where
  tri := (univ.image fun i => {i, i + 1, i + 3}) ∪ univ.image fun i => {i, i + 2, i + 3}
  card_eq := by decide +kernel
  edge := by decide +kernel
  link v := TriSurface.link_of_cycle (n := 5) (fun i => v + ![1, 3, 2, 6, 4, 5] i)
    (by revert v; decide +kernel) (by revert v; decide +kernel)

/-- The torus with seven vertices is orientable: the positive orders are the rotations of
`i, i + 1, i + 3` and of `i, i + 3, i + 2`. -/
theorem torus7_orientable : torus7.Orientable :=
  ⟨{pos := fun u v w => ∃ i, (u, v, w) = (i, i + 1, i + 3) ∨ (v, w, u) = (i, i + 1, i + 3) ∨
      (w, u, v) = (i, i + 1, i + 3) ∨ (u, v, w) = (i, i + 3, i + 2) ∨
      (v, w, u) = (i, i + 3, i + 2) ∨ (w, u, v) = (i, i + 3, i + 2)
    mem := by decide +kernel
    rot := by decide +kernel
    swap := by decide +kernel
    opposite := by decide +kernel }⟩

/-- The torus with seven vertices has the Euler number `7 - 21 + 14 = 0`. -/
theorem torus7_counts : Fintype.card (Fin 7) = 7 ∧ torus7.edges = 21 ∧ #torus7.tri = 14 := by
  decide +kernel

/-- A triangulation of the projective plane with nine vertices. The octahedron
`|u₀| + |u₁| + |u₂| = 1` has six vertices. The midpoints of its edges divide each face into four
triangles, and `u ↦ -u` identifies opposite points. The vertex `(k, none)` is the `k`-th coordinate
axis. The vertex `(k, some s)` is the line through `e_{k+1} + e_{k+2}` for `s = false` and through
`e_{k+1} - e_{k+2}` for `s = true`; the indices are taken modulo `3`. There are four triangles at
each axis and four triangles of midpoints. -/
def plane9 : TriSurface (Fin 3 × Option Bool) where
  tri := (univ.image fun p : Fin 3 × Bool × Bool =>
      {(p.1, none), (p.1 + 1, some p.2.1), (p.1 + 2, some p.2.2)}) ∪
    univ.image fun p : Bool × Bool => {(0, some p.1), (1, some p.2), (2, some (xor p.1 p.2))}
  card_eq := by decide +kernel
  edge := by decide +kernel
  link := by
    rintro ⟨k, _ | s⟩
    · exact TriSurface.link_of_cycle (n := 3) ![(k + 1, some false), (k + 2, some false),
        (k + 1, some true), (k + 2, some true)] (by revert k; decide +kernel)
        (by revert k; decide +kernel)
    · exact TriSurface.link_of_cycle (n := 5) ![(k + 1, none), (k + 2, some false),
        (k + 1, some s), (k + 2, none), (k + 1, some !s), (k + 2, some true)]
        (by revert k s; decide +kernel) (by revert k s; decide +kernel)

/-- `plane9` has the Euler number `9 - 24 + 16 = 1`. -/
theorem plane9_counts : Fintype.card (Fin 3 × Option Bool) = 9 ∧ plane9.edges = 24 ∧
    #plane9.tri = 16 := by decide +kernel

end HouseholderSeam
