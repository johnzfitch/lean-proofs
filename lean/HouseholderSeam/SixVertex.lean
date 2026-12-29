/-
"The Householder Seam is the Self-Cup of the Tautological Class", Section 11, the paragraph on the
cohomology of `ℝP²`: the triangulation with six vertices, over the field with two elements.

The ten facets are those of the paper's script `verify.py`, with the vertices numbered from `0`. The
file proves every number that the paragraph states: `(|V|, |E|, |F|) = (6, 15, 10)`, Euler number
`1`, every edge in exactly two facets (`edge_two_facets`), the Betti numbers `(1, 1, 1)`
(`finrank_h0`, `finrank_h1`, `finrank_h2`), and for the generator `a` of `H¹` that `a ⌣ a` is equal
to the Bockstein of the integral lift at every facet and is not a coboundary, with the sum `1` over
the facets (`bockstein_eq_cup`, `sum_cup_gen`, `cup_gen_not_mem`). For every cocycle in the class
of `a` the cup square is nonzero at an odd number of the ten facets (`sum_cup`). It also proves that
the complex is a closed connected surface (`link_cycle`; with Euler number `1` this is the
projective plane, by the classification of surfaces, which is not used), and that no triangulation
of a closed surface with Euler number `1` has fewer than six vertices (`six_le_vertices`), which is
the word "minimal" of the paper.

The cochain groups are those of the simplicial complex. The comparison of their cohomology with the
Čech groups `H1` and `H2` of `ℝP²` is not proved; `a² ≠ 0` in the Čech group is
`sq_aRP_ne_zero_iff` in `ProjectiveSeam.lean`, by a different proof.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

namespace HouseholderSeam

open Finset

/-! ### The complex -/

/-- The ten facets, each with increasing vertices. -/
def SixVertex.facet : Fin 10 → Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 2, 4], ![0, 3, 5], ![0, 4, 5], ![1, 2, 5], ![1, 3, 4], ![1, 4, 5],
    ![2, 3, 4], ![2, 3, 5]]

/-- The edges: all fifteen pairs `i < j` of vertices. -/
abbrev SixVertex.Edge : Type := {p : Fin 6 × Fin 6 // p.1 < p.2}

lemma SixVertex.facet_lt : ∀ t, facet t 0 < facet t 1 ∧ facet t 1 < facet t 2 := by decide

/-- The edge `v₀v₁` of the facet `v₀v₁v₂`. -/
def SixVertex.e01 (t : Fin 10) : Edge := ⟨(facet t 0, facet t 1), (facet_lt t).1⟩

/-- The edge `v₁v₂` of the facet `v₀v₁v₂`. -/
def SixVertex.e12 (t : Fin 10) : Edge := ⟨(facet t 1, facet t 2), (facet_lt t).2⟩

/-- The edge `v₀v₂` of the facet `v₀v₁v₂`. -/
def SixVertex.e02 (t : Fin 10) : Edge :=
  ⟨(facet t 0, facet t 2), (facet_lt t).1.trans (facet_lt t).2⟩

/-- `(|V|, |E|, |F|) = (6, 15, 10)` and the Euler number is `1`. The facets are ten different sets
of vertices. -/
theorem SixVertex.counts : Fintype.card (Fin 6) = 6 ∧ Fintype.card Edge = 15 ∧
    (univ.image fun t => univ.image (facet t)).card = 10 ∧
    (Fintype.card (Fin 6) : ℤ) - Fintype.card Edge + Fintype.card (Fin 10) = 1 := by decide

/-- Every edge is in exactly two facets. In particular each of the fifteen pairs is an edge of the
complex. -/
theorem SixVertex.edge_two_facets : ∀ e : Edge,
    (univ.filter fun t => e01 t = e ∨ e12 t = e ∨ e02 t = e).card = 2 := by decide

/-- The five neighbours of a vertex, in the cyclic order of its link. -/
def SixVertex.link : Fin 6 → Fin 5 → Fin 6 :=
  ![![1, 2, 4, 5, 3], ![0, 2, 5, 4, 3], ![0, 1, 5, 3, 4], ![0, 1, 4, 2, 5], ![0, 2, 3, 1, 5],
    ![0, 3, 2, 1, 4]]

/-- The link of every vertex `v` is a cycle of length five through the other vertices: the facets
at `v` are the sets `{v, w_k, w_{k+1}}` for the cyclic order `w` of the other five vertices. So the
complex is a closed surface. -/
theorem SixVertex.link_cycle : ∀ v : Fin 6, Function.Injective (link v) ∧ (∀ k, link v k ≠ v) ∧
    ∀ s : Finset (Fin 6), v ∈ s ∧ (∃ t, univ.image (facet t) = s) ↔
      ∃ k, s = {v, link v k, link v (k + 1)} := by
  decide +kernel

/-! ### No closed surface with Euler number one has fewer than six vertices -/

/-- "Minimal" in Section 11: let `F` be a nonempty set of triangles on `V`, let `E` be the set of
their edges, and suppose that every edge is in exactly two triangles. If `|V| - |E| + |F| = 1`, then
`V` has at least six elements. -/
theorem SixVertex.six_le_vertices {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (E : Finset (Finset V)) (hF : F.Nonempty) (h3 : ∀ t ∈ F, t.card = 3)
    (hE : ∀ e, e ∈ E ↔ e.card = 2 ∧ ∃ t ∈ F, e ⊆ t)
    (h2 : ∀ e ∈ E, (F.filter fun t => e ⊆ t).card = 2)
    (hχ : (Fintype.card V : ℤ) - E.card + F.card = 1) : 6 ≤ Fintype.card V := by
  have h : 2 * E.card = 3 * F.card := by
    have h4 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := F)
      (fun e t : Finset V => e ⊆ t)
    simp only [bipartiteAbove, bipartiteBelow] at h4
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, sum_congr rfl (g := fun _ => 3), sum_const,
      smul_eq_mul] at h4
    · omega
    · intro t ht
      have h5 : (E.filter fun e => e ⊆ t) = t.powersetCard 2 := by
        ext e
        rw [mem_filter, hE, mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, t, ht, h.1⟩, h.1⟩⟩
      rw [h5, card_powersetCard, h3 t ht]; rfl
  have h6 : E.card ≤ (Fintype.card V).choose 2 := by
    rw [← card_univ, ← card_powersetCard]
    exact card_le_card fun e he => mem_powersetCard.2 ⟨subset_univ _, ((hE e).1 he).1⟩
  have h7 : 0 < F.card := hF.card_pos
  by_contra h8
  have h9 : Fintype.card V ≤ 5 := by omega
  generalize Fintype.card V = v at *
  interval_cases v <;> simp [Nat.choose] at h6 <;> omega

/-! ### Cochains -/

/-- Cochains of degree zero with values in the field with two elements. -/
abbrev SixVertex.C0 : Type := Fin 6 → ZMod 2
/-- Cochains of degree one. -/
abbrev SixVertex.C1 : Type := Edge → ZMod 2
/-- Cochains of degree two. -/
abbrev SixVertex.C2 : Type := Fin 10 → ZMod 2

/-- The coboundary `(δf)(ij) = f(j) - f(i)`. -/
def SixVertex.d0 : C0 →ₗ[ZMod 2] C1 where
  toFun f e := f e.1.2 - f e.1.1
  map_add' f g := by ext e; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The coboundary `(δc)(v₀v₁v₂) = c(v₁v₂) - c(v₀v₂) + c(v₀v₁)`. -/
def SixVertex.d1 : C1 →ₗ[ZMod 2] C2 where
  toFun c t := c (e12 t) - c (e02 t) + c (e01 t)
  map_add' f g := by ext t; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The Alexander-Whitney product `(b ⌣ c)(v₀v₁v₂) = b(v₀v₁) c(v₁v₂)`. -/
def SixVertex.cup (b c : C1) : C2 := fun t => b (e01 t) * c (e12 t)

/-- The cocycle `a`, equal to one on the edges `14, 15, 23, 25, 34`. -/
def SixVertex.gen : C1 := fun e =>
  if e.1 = (1, 4) ∨ e.1 = (1, 5) ∨ e.1 = (2, 3) ∨ e.1 = (2, 5) ∨ e.1 = (3, 4) then 1 else 0

theorem SixVertex.d1_d0 (f : C0) : d1 (d0 f) = 0 := by
  ext t; simp only [d1, d0, LinearMap.coe_mk, AddHom.coe_mk, e01, e12, e02, Pi.zero_apply]; ring

theorem SixVertex.d1_gen : d1 gen = 0 := by decide

/-- A cocycle is a coboundary up to a multiple of `a`. The value at the vertex `v ≠ 0` of the
cochain of degree zero is the value of the cocycle at the edge `0v`. After the subtraction the
cocycle vanishes on these five edges, so by the five facets at `0` it vanishes on five further
edges, and by the other five facets it takes one value on the remaining five edges. -/
theorem SixVertex.cocycle_eq {c : C1} (hc : d1 c = 0) :
    ∃ (f : C0) (s : ZMod 2), c = d0 f + s • gen := by
  have h0 : c ⟨(1, 2), by decide⟩ - c ⟨(0, 2), by decide⟩ + c ⟨(0, 1), by decide⟩ = 0 :=
    congrFun hc 0
  have h1 : c ⟨(1, 3), by decide⟩ - c ⟨(0, 3), by decide⟩ + c ⟨(0, 1), by decide⟩ = 0 :=
    congrFun hc 1
  have h2 : c ⟨(2, 4), by decide⟩ - c ⟨(0, 4), by decide⟩ + c ⟨(0, 2), by decide⟩ = 0 :=
    congrFun hc 2
  have h3 : c ⟨(3, 5), by decide⟩ - c ⟨(0, 5), by decide⟩ + c ⟨(0, 3), by decide⟩ = 0 :=
    congrFun hc 3
  have h4 : c ⟨(4, 5), by decide⟩ - c ⟨(0, 5), by decide⟩ + c ⟨(0, 4), by decide⟩ = 0 :=
    congrFun hc 4
  have h5 : c ⟨(2, 5), by decide⟩ - c ⟨(1, 5), by decide⟩ + c ⟨(1, 2), by decide⟩ = 0 :=
    congrFun hc 5
  have h6 : c ⟨(3, 4), by decide⟩ - c ⟨(1, 4), by decide⟩ + c ⟨(1, 3), by decide⟩ = 0 :=
    congrFun hc 6
  have h7 : c ⟨(4, 5), by decide⟩ - c ⟨(1, 5), by decide⟩ + c ⟨(1, 4), by decide⟩ = 0 :=
    congrFun hc 7
  have h8 : c ⟨(3, 4), by decide⟩ - c ⟨(2, 4), by decide⟩ + c ⟨(2, 3), by decide⟩ = 0 :=
    congrFun hc 8
  have h9 : c ⟨(3, 5), by decide⟩ - c ⟨(2, 5), by decide⟩ + c ⟨(2, 3), by decide⟩ = 0 :=
    congrFun hc 9
  refine ⟨![0, c ⟨(0, 1), by decide⟩, c ⟨(0, 2), by decide⟩, c ⟨(0, 3), by decide⟩,
    c ⟨(0, 4), by decide⟩, c ⟨(0, 5), by decide⟩], c ⟨(1, 4), by decide⟩ -
      (c ⟨(0, 4), by decide⟩ - c ⟨(0, 1), by decide⟩), funext ?_⟩
  rintro ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  all_goals simp [d0, gen]
  all_goals grind

/-- The cocycle `a` is not a coboundary: its sum over the cycle `0, 1, 4` is one. -/
theorem SixVertex.gen_not_mem : gen ∉ LinearMap.range d0 := by
  rintro ⟨f, hf⟩
  have h1 : f 1 - f 0 = 0 := (congrFun hf ⟨(0, 1), by decide⟩).trans (by decide)
  have h2 : f 4 - f 1 = 1 := (congrFun hf ⟨(1, 4), by decide⟩).trans (by decide)
  have h3 : f 4 - f 0 = 0 := (congrFun hf ⟨(0, 4), by decide⟩).trans (by decide)
  exact zero_ne_one (α := ZMod 2) (by linear_combination h1 + h2 - h3)

/-- The sum over the facets of a coboundary is zero, because every edge is in two facets. -/
theorem SixVertex.sum_d1 (c : C1) : ∑ t, d1 c t = 0 := by
  have h : ∀ e : Edge, ∑ t, d1 (fun j => if e = j then 1 else 0) t = 0 := by decide +kernel
  let f : C1 →ₗ[ZMod 2] ZMod 2 := (∑ t, LinearMap.proj t) ∘ₗ d1
  have hf : ∀ c, f c = ∑ t, d1 c t := fun c => by simp [f]
  rw [← hf, LinearMap.pi_apply_eq_sum_univ]
  exact sum_eq_zero fun e _ => by rw [hf, h, smul_zero]

/-! ### The Betti numbers -/

/-- `H⁰` of the complex. -/
abbrev SixVertex.H0 : Type := LinearMap.ker d0
/-- `H¹` of the complex: cocycles modulo coboundaries. -/
abbrev SixVertex.H1 : Type := LinearMap.ker d1 ⧸ (LinearMap.range d0).submoduleOf (LinearMap.ker d1)
/-- `H²` of the complex. -/
abbrev SixVertex.H2 : Type := C2 ⧸ LinearMap.range d1

/-- `b₀ = 1`. -/
theorem SixVertex.finrank_h0 : Module.finrank (ZMod 2) H0 = 1 := by
  refine finrank_eq_one ⟨fun _ => 1, ?_⟩ (fun h => ?_) fun ⟨f, hf⟩ => ⟨f 0, Subtype.ext ?_⟩
  · rw [LinearMap.mem_ker]; ext e; exact sub_self _
  · exact one_ne_zero (congrFun (congrArg Subtype.val h) (0 : Fin 6))
  · have h : ∀ v (hv : 0 < v), f v - f 0 = 0 := fun v hv =>
      congrFun (LinearMap.mem_ker.1 hf) ⟨(0, v), hv⟩
    ext v
    change f 0 * 1 = f v
    rcases eq_or_ne v 0 with rfl | hv
    · exact mul_one _
    · rw [mul_one, sub_eq_zero.1 (h v (Fin.pos_of_ne_zero hv))]

/-- `b₁ = 1`, and the class of `a` generates `H¹`. -/
theorem SixVertex.finrank_h1 : Module.finrank (ZMod 2) H1 = 1 := by
  refine finrank_eq_one (Submodule.Quotient.mk ⟨gen, d1_gen⟩) (fun h => ?_) fun w => ?_
  · exact gen_not_mem ((Submodule.Quotient.mk_eq_zero
      ((LinearMap.range d0).submoduleOf (LinearMap.ker d1))).1 h)
  · obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨f, s, h⟩ := cocycle_eq (LinearMap.mem_ker.1 hc)
    refine ⟨s, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    refine ⟨-f, ?_⟩
    change d0 (-f) = s • gen - c
    rw [h, map_neg]; abel

/-- `b₂ = 1`. -/
theorem SixVertex.finrank_h2 : Module.finrank (ZMod 2) H2 = 1 := by
  have h0 := LinearMap.finrank_range_add_finrank_ker d0
  have h1 := LinearMap.finrank_range_add_finrank_ker d1
  have hle : LinearMap.range d0 ≤ LinearMap.ker d1 := by
    rintro _ ⟨f, rfl⟩; exact d1_d0 f
  have h2 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d0).submoduleOf (LinearMap.ker d1))
  have h3 := Submodule.finrank_quotient_add_finrank (LinearMap.range d1)
  rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq] at h2
  have h4 := finrank_h0
  have h5 := finrank_h1
  have h6 := counts.2.1
  rw [Module.finrank_fintype_fun_eq_card] at h0 h1 h3
  rw [Fintype.card_fin] at h0 h3
  change Module.finrank (ZMod 2) (C2 ⧸ LinearMap.range d1) = 1
  change Module.finrank (ZMod 2) (LinearMap.ker d0) = 1 at h4
  change Module.finrank (ZMod 2) (LinearMap.ker d1 ⧸ _) = 1 at h5
  omega

/-! ### The cup square and the Bockstein -/

/-- The integral lift of a cochain with values in `{0, 1}`. -/
def SixVertex.lift (c : C1) (e : Edge) : ℤ := (c e).val

/-- The Bockstein of a cocycle, computed with the integral lift, is the cup square at every facet:
the integral coboundary of the lift is `2k` with `k ≡ (c ⌣ c)(t)` modulo two. This holds for every
cocycle, in particular for `a`. -/
theorem SixVertex.bockstein_eq_cup {c : C1} (hc : d1 c = 0) (t : Fin 10) :
    ∃ k : ℤ, lift c (e12 t) - lift c (e02 t) + lift c (e01 t) = 2 * k ∧
      (k : ZMod 2) = cup c c t := by
  have h : ∀ x y z : ZMod 2, x - z + y = 0 →
      (x.val : ℤ) - z.val + y.val = 2 * (y.val * x.val) ∧
        ((y.val * x.val : ℤ) : ZMod 2) = y * x := by decide
  exact ⟨_, h _ _ _ (congrFun hc t)⟩

/-- The sum of `a ⌣ a` over the ten facets is one. -/
theorem SixVertex.sum_cup_gen : ∑ t, cup gen gen t = 1 := by decide

/-- For every cocycle `c` that is not a coboundary, the sum of `c ⌣ c` over the facets is one. So
the number of facets at which `c ⌣ c` is not zero is odd, and `c ⌣ c` is zero at some of the ten
facets. -/
theorem SixVertex.sum_cup {c : C1} (hc : d1 c = 0) (h : c ∉ LinearMap.range d0) :
    ∑ t, cup c c t = 1 ∧ Odd (univ.filter fun t => cup c c t ≠ 0).card ∧
      ∃ t, cup c c t = 0 := by
  have h1 : ∀ f : Fin 6 → ZMod 2, ∑ t, cup (d0 f + gen) (d0 f + gen) t = 1 ∧
      Odd (univ.filter fun t => cup (d0 f + gen) (d0 f + gen) t ≠ 0).card ∧
        ∃ t, cup (d0 f + gen) (d0 f + gen) t = 0 := by decide +kernel
  obtain ⟨f, s, rfl⟩ := cocycle_eq hc
  have hs : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rcases hs s with rfl | rfl
  · exact absurd ⟨f, by rw [zero_smul, add_zero]⟩ h
  · rw [one_smul]; exact h1 f

/-- The cup square `a ⌣ a` is not a coboundary: `a² ≠ 0` in `H²` of the complex. -/
theorem SixVertex.cup_gen_not_mem : cup gen gen ∉ LinearMap.range d1 := by
  rintro ⟨c, hc⟩
  exact zero_ne_one (α := ZMod 2) (by rw [← sum_d1 c, hc, sum_cup_gen])

/-- The class of `a ⌣ a` generates `H²`. -/
theorem SixVertex.cup_gen_generates (w : H2) :
    ∃ s : ZMod 2, s • (Submodule.Quotient.mk (cup gen gen) : H2) = w :=
  (finrank_eq_one_iff_of_nonzero' _ fun h => cup_gen_not_mem
    ((Submodule.Quotient.mk_eq_zero _).1 h)).1 finrank_h2 w

end HouseholderSeam
