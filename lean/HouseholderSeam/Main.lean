/-
"The Householder Seam is the Self-Cup of the Tautological Class", Theorem 8.1, Theorem 9.1(3), Scope
note 9.1 and Non-examples 10.1 and 10.2, in the Čech cohomology groups of `CechGroups.lean`.

`aClass m ∈ H¹(Refl m; ℤ/2)` is the class of the pivot signs, `Refl m` is the space of reflectors
(which is `ℝP^{m-1}`, see `Projective.lean`), and `[κ]` is the class of the triple defect of any
choice of edge lifts for the axis line. The main statements:

* `seam`: for `m ≥ 3`, `w₁(λ) = a` and `[κ] = β(a) = a ⌣ a ≠ 0`;
* `eq_zero_or_eq_aClass`, `aClass_ne_zero`: `H¹(Refl m; ℤ/2) = {0, a}` with `a ≠ 0` for `m ≥ 2`;
* `sq_aClass_ne_zero_iff`: `a ⌣ a ≠ 0` iff `m ≥ 3`;
* `aClass_no_lift`: for `m ≥ 3`, `a` has no lift to `H¹(Refl m; ℤ/4)`;
* `map_vector`, `map_vector_sq`: `a` and `a ⌣ a` pull back to zero along every family of reflectors
  with a continuous choice of the Householder vector, in particular on the sphere;
* `link_sq_ne_zero`: `a ⌣ a` is detected on every projective link of a seam;
* `H2_discrete`: `H²` of a discrete space, such as the link `S⁰` of a wall, is `0`.
-/
import HouseholderSeam.EdgeLift
import HouseholderSeam.Sphere
import Mathlib.Topology.Order.Basic

namespace HouseholderSeam

open Set Topology

universe v

variable {m : ℕ}

/-! ### The class `a` and its square -/

/-- **Theorem 8.1(1)**: `a ≠ 0` for `m ≥ 2`. -/
theorem aClass_ne_zero (hm : 2 ≤ m) : aClass m ≠ 0 := fun h => by
  obtain ⟨κ, W, r, hW, hr, h⟩ := H1.mk_eq_zero_iff.1 h
  exact pivot_not_cob hm hW hr h

/-- **Theorem 8.1(1)**, "the generator of `H¹(ℝP^{m-1}; ℤ/2)`": for `m ≥ 2` the group has the two
elements `0` and `a`. -/
theorem eq_zero_or_eq_aClass (hm : 2 ≤ m) (x : H1 (Refl m) (ZMod 2)) : x = 0 ∨ x = aClass m := by
  induction x using H1.ind with | _ c
  rcases cocycle_refl hm c.cover c.isCocycle with h | h
  · exact Or.inl (H1.mk_eq_zero_iff.2 ⟨c.ι, c.U, id, c.cover, fun _ => subset_rfl, h⟩)
  · exact Or.inr (H1.mk_eq_iff.2 ⟨c.ι × Fin m, fun p => c.U p.1 ∩ chart p.2, Prod.fst, Prod.snd,
      c.cover.inter (isCover_chart m), fun _ _ hx => hx.1, fun _ _ hx => hx.2, h⟩)

/-- **Theorem 8.1(2)**, `a² ≠ 0` in `H²(ℝP^{m-1}; ℤ/2)` for `m ≥ 3`. -/
theorem sq_aClass_ne_zero (hm : 3 ≤ m) : (aClass m).sq ≠ 0 := fun h => by
  obtain ⟨κ, W, r, hW, hr, h⟩ := H2.mk_eq_zero_iff.1 h
  exact cupSq_pivot_not_cob hm hW hr h

/-- **Non-example 10.1** and the last clause of **Theorem 8.1**: `a² = 0` for `m = 2`. -/
theorem sq_aClass_eq_zero (hm : m ≤ 2) : (aClass m).sq = 0 :=
  H2.mk_eq_zero_iff.2 ⟨Fin m, chart, id, isCover_chart m, fun _ => subset_rfl, cupSq_pivot_cob hm⟩

/-- The class `a²` is nonzero exactly for `m ≥ 3`. -/
theorem sq_aClass_ne_zero_iff : (aClass m).sq ≠ 0 ↔ 3 ≤ m :=
  ⟨fun h => by by_contra h'; exact h (sq_aClass_eq_zero (by omega)), sq_aClass_ne_zero⟩

/-- **Theorem 9.1(3)**: for `m ≥ 3` the class `a` has no lift to `H¹(ℝP^{m-1}; ℤ/4)`. -/
theorem aClass_no_lift (hm : 3 ≤ m) : ¬ ∃ y : H1 (Refl m) (ZMod 4), y.red = aClass m := fun h =>
  sq_aClass_ne_zero hm ((H1.sq_eq_zero_iff _).2 h)

/-- **Theorem 8.1**, (1) and (2), in Čech form. Let `m ≥ 3`, let `F` be any system of unit frames of
the axis line `λ` over the space of reflectors, and let `ζ` be any choice of edge lifts,
`ζ_{ij}² = det g_{ij}`, `ζ_{ji} = ζ_{ij}⁻¹`. Then `w₁(λ) = a`, and the class of the triple defect
`κ` is `[κ] = β(w₁(λ)) = w₁(λ) ⌣ w₁(λ) = a ⌣ a ≠ 0`. The names `w₂(E ⊕ E)` and `(Bρ ∘ f)^* 𝔪` of
this class are not part of the statement; for the metaplectic group see `Metaplectic.lean`. -/
theorem seam (hm : 3 ≤ m) (F : Framing (axis m) Unit) (ζ : EdgeLift F.toOBundle) :
    F.w1 = aClass m ∧ ζ.kappaClass = F.w1.bock ∧ ζ.kappaClass = F.w1.sq ∧
      ζ.kappaClass = (aClass m).sq ∧ ζ.kappaClass ≠ 0 := by
  have h1 := w1_axis F
  have h2 : ζ.kappaClass = F.w1.sq := ζ.kappaClass_eq_sq
  have h3 : ζ.kappaClass = (aClass m).sq := by rw [h2, h1]
  exact ⟨h1, ζ.kappaClass_eq_bock, h2, h3, h3 ▸ sq_aClass_ne_zero hm⟩

/-- The last clause of **Theorem 8.1**: for `m = 2` the class of the triple defect vanishes. -/
theorem seam_two (F : Framing (axis 2) Unit) (ζ : EdgeLift F.toOBundle) : ζ.kappaClass = 0 := by
  rw [ζ.kappaClass_eq_sq]
  exact (congrArg H1.sq (w1_axis F)).trans (sq_aClass_eq_zero le_rfl)

/-! ### Families of vectors -/

/-- **Scope note 9.1**, on the cover by the charts: along a continuous family `u` of nonzero vectors
the pivot signs are a coboundary, because the sign of `u_i` is a function on the family. -/
theorem pullback_vector_cob {X : Type*} [TopologicalSpace X] {u : X → Fin m → ℝ}
    (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) :
    IsCob1 (fun i => (fun x => Refl.mk (u x) (h0 x)) ⁻¹' chart i)
      fun i j x => pivot i j (Refl.mk (u x) (h0 x)) := by
  refine ⟨fun i x => sb (u x i), fun i => ?_, fun i j x hi hj => ?_⟩
  · refine continuousOn_sb.comp (continuous_pi_iff.1 hu i).continuousOn fun x hx => ?_
    exact (mk_mem_chart (h0 x) i).1 hx
  · change sb (u x j) - sb (u x i) = pivot i j (Refl.mk (u x) (h0 x))
    rw [pivot_mk (h0 x) ((mk_mem_chart (h0 x) i).1 hi) ((mk_mem_chart (h0 x) j).1 hj)]
    generalize sb (u x i) = p; generalize sb (u x j) = q
    revert p q; decide

section Families

variable {X : Type} [TopologicalSpace X] {u : X → Fin m → ℝ}

/-- The family of reflectors of a continuous family of nonzero vectors. -/
noncomputable def reflFamily (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) : C(X, Refl m) :=
  ⟨fun x => Refl.mk (u x) (h0 x), Refl.continuous_mk hu h0⟩

/-- **Scope note 9.1**: if `u : X → ℝ^m ∖ 0` is continuous, then `a` pulls back to zero along
`[u] : X → ℝP^{m-1}`. -/
theorem map_vector (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) :
    H1.map (reflFamily hu h0) (aClass m) = 0 :=
  H1.mk_eq_zero_iff.2 ⟨Fin m, _, id, (isCover_chart m).preimage (reflFamily hu h0).continuous,
    fun _ => subset_rfl, pullback_vector_cob hu h0⟩

/-- **Scope note 9.1**: and so does `a²`. -/
theorem map_vector_sq (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) :
    H2.map (reflFamily hu h0) (aClass m).sq = 0 := by
  rw [← H1.sq_map, map_vector, H1.sq_zero]

end Families

/-! ### The sphere link and the projective links -/

/-- The map `S^{m-1} → Refl m`, `x ↦ H(x)`, from the sphere of vectors to the space of
reflectors. -/
noncomputable def axC (m : ℕ) : C(Sph m, Refl m) := ⟨ax, continuous_ax⟩

/-- **Non-example 10.2**: `H¹(S^{m-1}; A) = 0` for `m ≥ 3`, for every discrete group `A`. -/
theorem H1_sphere (hm : 3 ≤ m) {A : Type v} [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [IsTopologicalAddGroup A] (x : H1 (Sph m) A) : x = 0 := by
  induction x using H1.ind with | _ c
  exact H1.mk_eq_zero_iff.2 ⟨c.ι, c.U, id, c.cover, fun _ => subset_rfl,
    isCob1_sphere hm c.cover c.isCocycle⟩

/-- **Theorem 8.1(3)** and **Non-example 10.2**: `a` and `a²` vanish on the sphere link `S^{m-1}`.
This holds for every `m`. -/
theorem sphere_link : H1.map (axC m) (aClass m) = 0 ∧ H2.map (axC m) (aClass m).sq = 0 := by
  have hu : Continuous fun x : Sph m => x.1.ofLp :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  exact ⟨map_vector hu Sph.ne_zero, map_vector_sq hu Sph.ne_zero⟩

/-- The projective link at `(y, t)` of a seam with normal model `Y × (0, ε) × ℝP^{m-1}`. -/
def link {Y : Type} [TopologicalSpace Y] {ε : ℝ} (y : Y) (t : Ioo 0 ε) :
    C(Refl m, Y × Ioo 0 ε × Refl m) := ⟨fun H => (y, t, H), by fun_prop⟩

/-- The projection of the normal model to the space of reflectors. -/
def toRefl (Y : Type) [TopologicalSpace Y] (ε : ℝ) : C(Y × Ioo 0 ε × Refl m, Refl m) :=
  ⟨fun p => p.2.2, by fun_prop⟩

/-- **Theorem 8.1(3)**: on a seam with normal model `Y × (0, ε) × ℝP^{m-1}` the class of the axis
line restricts to `a` on every projective link, and its square restricts to `a² ≠ 0`. In particular
the square is not zero on the normal model. -/
theorem link_sq_ne_zero (hm : 3 ≤ m) {Y : Type} [TopologicalSpace Y] {ε : ℝ} (y : Y)
    (t : Ioo 0 ε) : H1.map (link y t) (H1.map (toRefl Y ε) (aClass m)) = aClass m ∧
      H2.map (link y t) (H1.map (toRefl Y ε) (aClass m)).sq = (aClass m).sq ∧
      (H1.map (toRefl Y ε) (aClass m)).sq ≠ 0 := by
  have h1 : H1.map (link y t) (H1.map (toRefl Y ε) (aClass m)) = aClass m := by
    rw [← H1.map_comp]; exact H1.map_id _
  have h2 : H2.map (link y t) (H1.map (toRefl Y ε) (aClass m)).sq = (aClass m).sq := by
    rw [← H1.sq_map, h1]
  exact ⟨h1, h2, fun h => sq_aClass_ne_zero hm (by rw [← h2, h, map_zero])⟩

/-- On a discrete space every class of degree two is `0`. This applies to the link `S⁰` of a wall of
codimension one (**Remark 10.1**). -/
theorem H2_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {A : Type v}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (x : H2 X A) :
    x = 0 := by
  induction x using H2.ind with | _ c
  choose r hr using c.cover.exists_mem
  refine H2.mk_eq_zero_iff.2 ⟨X, fun p => {p}, r, ⟨fun _ => isOpen_discrete _, fun p => ⟨p, rfl⟩⟩,
    fun p _ h => h ▸ hr p, fun _ _ x => c.k (r x) (r x) (r x) x,
    fun _ _ => continuous_of_discreteTopology.continuousOn, ?_⟩
  rintro i j l x rfl rfl rfl
  simp [dl]

end HouseholderSeam
