/-
The Friedrichs extension of a closable form, for the supplement "Spectral Foundations of the Bridge
Theorem", Definition 1.1. This part is general functional analysis; Mathlib has unbounded operators
(`LinearPMap`) and their adjoints but not this construction.

Let `d` be a densely defined closable operator from a Hilbert space `H` to a Hilbert space `K`. Its
form is `q(u, v) = ⟨d u, d v⟩` on the domain of `d`. The Friedrichs extension `friedrichs d` is the
operator of the closure of the form: `u` is in its domain with the value `w` when `u` is in the
domain of the closure of `d` and `⟨d v, d u⟩ = ⟨v, w⟩` for all `v` in the domain of `d`.

* `friedrichs_isSelfAdjoint`, `friedrichs_nonneg`: it is self-adjoint and positive.
* `friedrichs_congr`: it is carried along by unitary equivalences.
* `eq_adjoint_of_essential`: if a restriction `S` of a self-adjoint operator `A` has the property
  that only `0` is orthogonal to the range of `S + 1`, then `A` is the adjoint of `S`.

Idea of the proof of self-adjointness (von Neumann): for `h ∈ H` let `(u, g)` be the orthogonal
projection of `(h, 0)` to the closed graph of `d` in `H ⊕ K`. Then `u` is in the domain and
`u + A u = h`. So `A + 1` is surjective, and a positive symmetric operator with this property is
self-adjoint.
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace MeasureDeformation

open LinearPMap
open scoped InnerProductSpace

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-! ### Closable operators -/

/-- The value `0` at `0` in the closure of the graph of a closable operator. -/
lemma closable_zero {d : H →ₗ.[𝕜] K} (hc : d.IsClosable) {g : K}
    (hg : ((0 : H), g) ∈ d.graph.topologicalClosure) : g = 0 := by
  obtain ⟨f', hf'⟩ := hc
  rw [hf'] at hg
  exact f'.graph_fst_eq_zero_snd hg rfl

/-- An operator with a densely defined formal adjoint is closable: it is enough that the vectors `w`
for which some `w'` satisfies `⟨w, d v⟩ = ⟨w', v⟩` for all `v` are dense. -/
lemma isClosable_of_dense {d : H →ₗ.[𝕜] K} {s : Set K} (hs : Dense s)
    (h : ∀ w ∈ s, ∃ w' : H, ∀ v : d.domain, ⟪w, d v⟫_𝕜 = ⟪w', (v : H)⟫_𝕜) : d.IsClosable := by
  have h0 : ∀ x ∈ d.graph.topologicalClosure, x.1 = 0 → x.2 = 0 := by
    rintro ⟨u, g⟩ hx hu
    simp only at hu ⊢
    subst hu
    refine hs.eq_zero_of_inner_right 𝕜 fun w hw => ?_
    obtain ⟨w', hw'⟩ := h w hw
    have hcl : IsClosed {x : H × K | ⟪w, x.2⟫_𝕜 = ⟪w', x.1⟫_𝕜} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h1 : (d.graph : Set (H × K)) ⊆ {x : H × K | ⟪w, x.2⟫_𝕜 = ⟪w', x.1⟫_𝕜} := by
      rintro ⟨a, b⟩ hab
      obtain ⟨v, h2, h3⟩ := (mem_graph_iff d).1 hab
      simp only at h2 h3
      simp only [Set.mem_ofPred_eq]
      rw [← h2, ← h3, hw']
    have h2 := closure_minimal h1 hcl hx
    simpa using h2
  exact ⟨d.graph.topologicalClosure.toLinearPMap, (Submodule.toLinearPMap_graph_eq _ h0).symm⟩

/-! ### The Friedrichs extension -/

/-- The graph of the operator of the closed form: pairs `(u, w)` such that `u` is in the form domain
and `⟨d v, d u⟩ = ⟨v, w⟩` for all `v` in the domain of `d`. -/
def friedrichsGraph (d : H →ₗ.[𝕜] K) : Submodule 𝕜 (H × H) where
  carrier := {p | ∃ g, (p.1, g) ∈ d.graph.topologicalClosure ∧
    ∀ v : d.domain, ⟪d v, g⟫_𝕜 = ⟪(v : H), p.2⟫_𝕜}
  zero_mem' := ⟨0, Submodule.zero_mem _, fun v => by simp⟩
  add_mem' := by
    rintro p q ⟨g, h1, h2⟩ ⟨g', h1', h2'⟩
    exact ⟨g + g', Submodule.add_mem _ h1 h1', fun v => by
      rw [inner_add_right, h2, h2', Prod.snd_add, inner_add_right]⟩
  smul_mem' := by
    rintro c p ⟨g, h1, h2⟩
    exact ⟨c • g, Submodule.smul_mem _ c h1, fun v => by
      rw [inner_smul_right, h2, Prod.smul_snd, inner_smul_right]⟩

/-- **The Friedrichs extension**: the operator of the closure of the form `⟨d u, d v⟩`. -/
noncomputable def friedrichs (d : H →ₗ.[𝕜] K) : H →ₗ.[𝕜] H := (friedrichsGraph d).toLinearPMap

/-- The definition of the Friedrichs extension in words of the graph. -/
theorem mem_friedrichs_graph {d : H →ₗ.[𝕜] K} (hd : Dense (d.domain : Set H)) (hc : d.IsClosable)
    {u w : H} : (u, w) ∈ (friedrichs d).graph ↔ ∃ g, (u, g) ∈ d.graph.topologicalClosure ∧
      ∀ v : d.domain, ⟪d v, g⟫_𝕜 = ⟪(v : H), w⟫_𝕜 := by
  rw [friedrichs, Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨u, w⟩ ⟨g, h1, h2⟩ hu
    simp only at hu h1 h2 ⊢
    subst hu
    have h3 := closable_zero hc h1
    subst h3
    exact hd.eq_zero_of_inner_right 𝕜 fun v hv => by rw [← h2 ⟨v, hv⟩, inner_zero_right]

/-- The form identity extends to the closure: `⟨g', g⟩ = ⟨u', w⟩` when `(u', g')` is in the closed
graph of `d` and `⟨d v, g⟩ = ⟨v, w⟩` on the domain. -/
lemma form_closure {d : H →ₗ.[𝕜] K} {g : K} {w : H}
    (h : ∀ v : d.domain, ⟪d v, g⟫_𝕜 = ⟪(v : H), w⟫_𝕜) {u' : H} {g' : K}
    (h' : (u', g') ∈ d.graph.topologicalClosure) : ⟪g', g⟫_𝕜 = ⟪u', w⟫_𝕜 := by
  have hcl : IsClosed {x : H × K | ⟪x.2, g⟫_𝕜 = ⟪x.1, w⟫_𝕜} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (fun x hx => ?_) hcl h'
  obtain ⟨a, b⟩ := x
  obtain ⟨v, h2, h3⟩ := (mem_graph_iff d).1 hx
  simp only at h2 h3
  simp only [Set.mem_ofPred_eq]
  rw [← h2, ← h3, h]

section complete

variable [CompleteSpace H]

/-- A symmetric operator `A` with `⟨A u, u⟩ ≥ 0` and `A + 1` surjective is self-adjoint. -/
theorem isSelfAdjoint_of_surjective {A : H →ₗ.[𝕜] H} (hs : A.IsFormalAdjoint A)
    (hp : ∀ u : A.domain, 0 ≤ RCLike.re ⟪(u : H), A u⟫_𝕜)
    (h1 : ∀ h, ∃ u : A.domain, (u : H) + A u = h) : IsSelfAdjoint A := by
  have hd : Dense (A.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro h hh
    obtain ⟨u, hu⟩ := h1 h
    have h2 := (Submodule.mem_orthogonal _ _).1 hh u u.2
    rw [← hu, inner_add_right, inner_self_eq_norm_sq_to_K] at h2
    have h3 := congrArg RCLike.re h2
    simp only [_root_.map_add, _root_.map_zero] at h3
    have h4 : RCLike.re ((‖(u : H)‖ : 𝕜) ^ 2) = ‖(u : H)‖ ^ 2 := by
      rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [h4] at h3
    have h5 : ‖(u : H)‖ = 0 := by nlinarith [hp u, norm_nonneg (u : H)]
    have h6 : u = 0 := Subtype.ext (norm_eq_zero.1 h5)
    rw [← hu, h6]; simp
  have hle : A ≤ A† := hs.le_adjoint hd
  rw [isSelfAdjoint_def]
  have hle' : A† ≤ A := by
    refine ⟨fun v hv => ?_, fun x y hxy => (hle.2 hxy.symm).symm⟩
    obtain ⟨u, hu⟩ := h1 (v + A† ⟨v, hv⟩)
    have h2 : v - u = 0 := by
      obtain ⟨x, hx⟩ := h1 (v - u)
      have h3 := adjoint_isFormalAdjoint hd ⟨v, hv⟩ x
      have h4 := hs u x
      have h5 : ⟪v - (u : H), v - u⟫_𝕜 = 0 := by
        have h7 : ⟪v - (u : H), (x : H) + A x⟫_𝕜 = 0 → ⟪v - (u : H), v - u⟫_𝕜 = 0 := by
          rw [hx]; exact id
        refine h7 ?_
        rw [inner_sub_left, inner_add_right, inner_add_right, ← h4, ← h3]
        have h6 := congrArg (fun z => ⟪z, (x : H)⟫_𝕜) hu
        simp only [inner_add_left] at h6
        linear_combination -h6
      exact inner_self_eq_zero.1 h5
    rw [sub_eq_zero.1 h2]
    exact u.2
  exact le_antisymm hle' hle

variable {d : H →ₗ.[𝕜] K}

omit [CompleteSpace H] in
/-- The Friedrichs extension is symmetric, and `⟨u, A u⟩ = ‖d u‖²` with the closure of `d`. -/
theorem friedrichs_symmetric (hd : Dense (d.domain : Set H)) (hc : d.IsClosable) :
    (friedrichs d).IsFormalAdjoint (friedrichs d) := by
  intro x y
  obtain ⟨g, h1, h2⟩ := (mem_friedrichs_graph hd hc).1 (mem_graph _ x)
  obtain ⟨g', h1', h2'⟩ := (mem_friedrichs_graph hd hc).1 (mem_graph _ y)
  rw [← form_closure h2' h1, ← inner_conj_symm, ← form_closure h2 h1', inner_conj_symm]

omit [CompleteSpace H] in
/-- **The Friedrichs extension is positive.** -/
theorem friedrichs_nonneg (hd : Dense (d.domain : Set H)) (hc : d.IsClosable)
    (u : (friedrichs d).domain) :
    ⟪(u : H), friedrichs d u⟫_𝕜 = (RCLike.re ⟪(u : H), friedrichs d u⟫_𝕜 : 𝕜) ∧
      0 ≤ RCLike.re ⟪(u : H), friedrichs d u⟫_𝕜 := by
  obtain ⟨g, h1, h2⟩ := (mem_friedrichs_graph hd hc).1 (mem_graph _ u)
  rw [← form_closure h2 h1, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

variable [CompleteSpace K]

/-- `A + 1` is surjective for the Friedrichs extension `A`. -/
theorem friedrichs_surjective (hd : Dense (d.domain : Set H)) (hc : d.IsClosable) (h : H) :
    ∃ u : (friedrichs d).domain, (u : H) + friedrichs d u = h := by
  set G : Submodule 𝕜 (WithLp 2 (H × K)) :=
    d.graph.topologicalClosure.comap (WithLp.linearEquiv 2 𝕜 (H × K)).toLinearMap with hG
  have hGc : IsClosed (G : Set (WithLp 2 (H × K))) :=
    d.graph.isClosed_topologicalClosure.preimage (WithLp.prod_continuous_ofLp 2 H K)
  have : CompleteSpace G := hGc.completeSpace_coe
  set z : WithLp 2 (H × K) := WithLp.toLp 2 (h, (0 : K)) with hz
  set x := G.starProjection z with hxdef
  have hx : x ∈ G := G.starProjection_apply_mem z
  have hxo : z - x ∈ Gᗮ := G.sub_starProjection_mem_orthogonal z
  have h1 : (x.fst, x.snd) ∈ d.graph.topologicalClosure := hx
  have h2 : (x.fst, h - x.fst) ∈ (friedrichs d).graph := by
    refine (mem_friedrichs_graph hd hc).2 ⟨x.snd, h1, fun v => ?_⟩
    have h3 : WithLp.toLp 2 ((v : H), d v) ∈ G :=
      d.graph.le_topologicalClosure (mem_graph d v)
    have h4 := (Submodule.mem_orthogonal _ _).1 hxo _ h3
    rw [WithLp.prod_inner_apply] at h4
    have h5 : ⟪(v : H), h - x.fst⟫_𝕜 + ⟪d v, 0 - x.snd⟫_𝕜 = 0 := h4
    rw [zero_sub, inner_neg_right] at h5
    exact (add_neg_eq_zero.1 h5).symm
  obtain ⟨u, h3, h4⟩ := (mem_graph_iff _).1 h2
  simp only at h3 h4
  exact ⟨u, by rw [h4, h3]; abel⟩

/-- **The Friedrichs extension is self-adjoint.** -/
theorem friedrichs_isSelfAdjoint (hd : Dense (d.domain : Set H)) (hc : d.IsClosable) :
    IsSelfAdjoint (friedrichs d) :=
  isSelfAdjoint_of_surjective (friedrichs_symmetric hd hc)
    (fun u => (friedrichs_nonneg hd hc u).2) (friedrichs_surjective hd hc)

end complete

/-! ### Unitary equivalence -/

section congr

variable {H' K' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [NormedAddCommGroup K']
  [InnerProductSpace 𝕜 K']

lemma closure_graph_congr {d : H →ₗ.[𝕜] K} {d' : H' →ₗ.[𝕜] K'} (U : H ≃ₗᵢ[𝕜] H') (V : K ≃ₗᵢ[𝕜] K')
    (h : ∀ u g, (u, g) ∈ d.graph ↔ (U u, V g) ∈ d'.graph) {u : H} {g : K}
    (hu : (u, g) ∈ d.graph.topologicalClosure) : (U u, V g) ∈ d'.graph.topologicalClosure := by
  have hc : Continuous fun x : H × K => (U x.1, V x.2) := by fun_prop
  exact map_mem_closure (f := fun x : H × K => (U x.1, V x.2)) hc hu fun x hx => (h x.1 x.2).1 hx

/-- **The Friedrichs extension under unitary maps**: if `V d U⁻¹ = d'`, then the Friedrichs
extension of `d'` is `U A U⁻¹` with the Friedrichs extension `A` of `d`. -/
theorem friedrichs_congr {d : H →ₗ.[𝕜] K} {d' : H' →ₗ.[𝕜] K'} (hd : Dense (d.domain : Set H))
    (hc : d.IsClosable) (hd' : Dense (d'.domain : Set H')) (hc' : d'.IsClosable) (U : H ≃ₗᵢ[𝕜] H')
    (V : K ≃ₗᵢ[𝕜] K') (h : ∀ u g, (u, g) ∈ d.graph ↔ (U u, V g) ∈ d'.graph) (u w : H) :
    (u, w) ∈ (friedrichs d).graph ↔ (U u, U w) ∈ (friedrichs d').graph := by
  have hinv : ∀ u g, (u, g) ∈ d'.graph ↔ (U.symm u, V.symm g) ∈ d.graph := fun u g => by
    rw [h, U.apply_symm_apply, V.apply_symm_apply]
  rw [mem_friedrichs_graph hd hc, mem_friedrichs_graph hd' hc']
  constructor
  · rintro ⟨g, h1, h2⟩
    refine ⟨V g, closure_graph_congr U V h h1, fun v => ?_⟩
    have h3 := (hinv _ _).1 (mem_graph d' v)
    obtain ⟨v', h4, h5⟩ := (mem_graph_iff d).1 h3
    simp only at h4 h5
    have h6 := h2 v'
    rw [h4, h5] at h6
    rw [← U.inner_map_map, ← V.inner_map_map, U.apply_symm_apply, V.apply_symm_apply] at h6
    exact h6
  · rintro ⟨g, h1, h2⟩
    refine ⟨V.symm g, ?_, fun v => ?_⟩
    · have := closure_graph_congr U.symm V.symm hinv h1
      rwa [U.symm_apply_apply] at this
    · have h3 := (h _ _).1 (mem_graph d v)
      obtain ⟨v', h4, h5⟩ := (mem_graph_iff d').1 h3
      simp only at h4 h5
      have h6 := h2 v'
      rw [h4, h5, U.inner_map_map] at h6
      rw [← V.inner_map_map, V.apply_symm_apply, h6]

end congr

/-- **When a self-adjoint operator is determined by a restriction.** Let `A` be self-adjoint and
positive, `S ≤ A` a restriction with dense domain, and suppose that only `w = 0` is orthogonal to
all `S v + v`. Then `A` is the adjoint of `S`. -/
theorem eq_adjoint_of_essential [CompleteSpace H] {A S : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A)
    (h1 : ∀ h, ∃ u : A.domain, (u : H) + A u = h) (hSA : S ≤ A) (hS : Dense (S.domain : Set H))
    (h0 : ∀ w : H, (∀ v : S.domain, ⟪w, S v + v⟫_𝕜 = 0) → w = 0) : A = S† := by
  have hAA : A.IsFormalAdjoint A := by
    have := adjoint_isFormalAdjoint hA.dense_domain
    rwa [isSelfAdjoint_def.1 hA] at this
  have hSA' : ∀ v : S.domain, ∃ v' : A.domain, (v' : H) = v ∧ A v' = S v := fun v =>
    ⟨⟨v, hSA.1 v.2⟩, rfl, (hSA.2 rfl).symm⟩
  have hle : A ≤ S† := IsFormalAdjoint.le_adjoint hS fun v x => by
    obtain ⟨v', h2, h3⟩ := hSA' v
    rw [← h2, ← h3, hAA]
  refine le_antisymm hle ⟨fun v hv => ?_, fun x y hxy => ?_⟩
  · obtain ⟨u, hu⟩ := h1 (v + S† ⟨v, hv⟩)
    have h2 : v - u = 0 := h0 _ fun s => by
      obtain ⟨s', h3, h4⟩ := hSA' s
      have h5 := adjoint_isFormalAdjoint hS ⟨v, hv⟩ s
      have h6 := hAA u s'
      rw [h3, h4] at h6
      have h7 := congrArg (fun z => ⟪z, (s : H)⟫_𝕜) hu
      simp only [inner_add_left] at h7
      simp only at h5
      rw [inner_sub_left, inner_add_right, inner_add_right, ← h5, ← h6]
      linear_combination -h7
    rw [sub_eq_zero.1 h2]
    exact u.2
  · exact (hle.2 hxy.symm).symm

end MeasureDeformation
