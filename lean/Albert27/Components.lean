/-
"Albert 27", Proposition 8.5: the two connected components of the set of Albert markings.

The set `𝒜(V,q)` of the cubic tensors `d'` with `(V,q,d') ≅ (V,q,d)` is the orbit `O(V,q)·d`. Here
it is shown that it has exactly two connected components, the orbits of `SO(V,q)` and of the
isometries of determinant -1. There are three steps.

* `SO(W)` is the identity component of `O(W)`. Every isometry is a product of reflections (Cartan
  and Dieudonné, in Mathlib), and the product `r_u r_v` of two reflections can be joined to
  `r_v r_v = 1` by moving `u` on the sphere.
* The two orbits are images of compact sets, so they are closed.
* The two orbits are disjoint, because `Aut(J)` is connected by `AutConnected.lean` and so lies in
  `SO(V,q)`. For `dim V = 8` this fails.
-/
import Albert27.AutConnected
import Albert27.Markings
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Instances.Matrix

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open scoped RealInnerProductSpace

noncomputable section

attribute [local instance] glTop

/-! ### The identity component of the orthogonal group -/

section Euclidean

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- The determinant is continuous on `GL(M)`. -/
lemma continuous_det_gl : Continuous fun g : M ≃ₗ[ℝ] M => LinearMap.det (g : M →ₗ[ℝ] M) := by
  let b := Module.finBasis ℝ M
  have h : ∀ g : M ≃ₗ[ℝ] M, LinearMap.det (g : M →ₗ[ℝ] M) =
      (LinearMap.toMatrix b b (g : M →ₗ[ℝ] M)).det := fun g => (LinearMap.det_toMatrix b _).symm
  simp only [h]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [LinearMap.toMatrix_apply]
  exact continuous_entry (b.coord i) (b j)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

variable (W) in
/-- `O(W)` as a group of linear maps. -/
def isoGroup : Subgroup (W ≃ₗ[ℝ] W) where
  carrier := {g | ∀ x y, ⟪g x, g y⟫ = ⟪x, y⟫}
  mul_mem' hg hh x y := by rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hg, hh]
  one_mem' _ _ := rfl
  inv_mem' {g} hg x y := by
    rw [← hg]
    change ⟪g (g.symm x), g (g.symm y)⟫ = _
    rw [g.apply_symm_apply, g.apply_symm_apply]

/-- An isometry as an element of `GL(W)`. -/
def isoHom : (W ≃ₗᵢ[ℝ] W) →* (W ≃ₗ[ℝ] W) where
  toFun g := g.toLinearEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

lemma isoHom_mem (g : W ≃ₗᵢ[ℝ] W) : isoHom g ∈ isoGroup W := fun x y => g.inner_map_map x y

/-- The reflection at the hyperplane orthogonal to `u`. -/
def hypRefl (u : W) : W ≃ₗ[ℝ] W := isoHom (ℝ ∙ u)ᗮ.reflection

lemma hypRefl_mem (u : W) : hypRefl u ∈ isoGroup W := isoHom_mem _

lemma hypRefl_apply {u : W} (hu : ‖u‖ = 1) (x : W) : hypRefl u x = x - (2 * ⟪u, x⟫) • u := by
  change (ℝ ∙ u)ᗮ.reflection x = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu]
  norm_num [two_smul, two_mul, add_smul]

lemma hypRefl_sq (u : W) : hypRefl u * hypRefl u = 1 := by
  rw [hypRefl, ← map_mul, Submodule.reflection_mul_reflection, map_one]

lemma hypRefl_zero : hypRefl (0 : W) = 1 := by
  ext x
  change (ℝ ∙ (0 : W))ᗮ.reflection x = x
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp

lemma hypRefl_smul {a : ℝ} (ha : a ≠ 0) (u : W) : hypRefl (a • u) = hypRefl u := by
  simp only [hypRefl, Submodule.span_singleton_smul_eq ha.isUnit]

variable [FiniteDimensional ℝ W]

lemma pair_mem (hW : 1 < finrank ℝ W) {u v : W} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    hypRefl u * hypRefl v ∈ idComp (isoGroup W) := by
  have h1 : 1 < Module.rank ℝ W := by rw [← Module.finrank_eq_rank]; exact_mod_cast hW
  have h2 : Continuous fun u : Metric.sphere (0 : W) 1 => hypRefl (u : W) * hypRefl v :=
    continuous_gl.2 fun φ z => by
      have e : ∀ u : Metric.sphere (0 : W) 1, φ ((hypRefl (u : W) * hypRefl v) z) =
          φ (hypRefl v z) - 2 * ⟪(u : W), hypRefl v z⟫ * φ u := fun u => by
        rw [LinearEquiv.mul_apply, hypRefl_apply (mem_sphere_zero_iff_norm.1 u.2), map_sub,
          map_smul, smul_eq_mul]
      simp only [e]
      exact continuous_const.sub ((continuous_const.mul
        (continuous_subtype_val.inner continuous_const)).mul
        ((LinearMap.continuous_of_finiteDimensional φ).comp continuous_subtype_val))
  have h3 : PreconnectedSpace (Metric.sphere (0 : W) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere h1 0 1)
  refine subset_idComp (isPreconnected_range h2)
    ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, hypRefl_sq v⟩ ?_ ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩
  rintro _ ⟨w, rfl⟩
  exact mul_mem (hypRefl_mem _) (hypRefl_mem _)

lemma hypRefl_mul_or (hW : 1 < finrank ℝ W) {e : W} (he : ‖e‖ = 1) {g : W ≃ₗ[ℝ] W}
    (hg : g ∈ isoGroup W) : g ∈ idComp (isoGroup W) ∨ hypRefl e * g ∈ idComp (isoGroup W) := by
  have key : ∀ l : List W, (l.map hypRefl).prod ∈ idComp (isoGroup W) ∨
      hypRefl e * (l.map hypRefl).prod ∈ idComp (isoGroup W) := fun l => by
    induction l with
    | nil => exact .inl (one_mem _)
    | cons v l ih =>
      rw [List.map_cons, List.prod_cons]
      by_cases hv : v = 0
      · rwa [hv, hypRefl_zero, one_mul]
      obtain ⟨u, hu, huv⟩ : ∃ u : W, ‖u‖ = 1 ∧ hypRefl v = hypRefl u :=
        ⟨‖v‖⁻¹ • v, norm_smul_inv_norm (𝕜 := ℝ) hv,
          (hypRefl_smul (inv_ne_zero (norm_ne_zero_iff.2 hv)) v).symm⟩
      rw [huv]
      rcases ih with h | h
      · refine .inr ?_
        rw [← mul_assoc]
        exact mul_mem (pair_mem hW he hu) h
      · refine .inl ?_
        have h1 := mul_mem (pair_mem hW hu he) h
        rwa [mul_assoc, ← mul_assoc (hypRefl e), hypRefl_sq, one_mul] at h1
  obtain ⟨l, -, hl⟩ := LinearIsometryEquiv.reflections_generate_dim (g.isometryOfInner hg)
  have h : g = (l.map hypRefl).prod := by
    have h1 : g = isoHom (g.isometryOfInner hg) := by ext; rfl
    rw [h1, hl, map_list_prod, List.map_map]
    rfl
  rw [h]
  exact key l

lemma det_hypRefl {e : W} (he : e ≠ 0) :
    LinearMap.det (hypRefl e : W →ₗ[ℝ] W) = -1 := by
  have h := Submodule.det_reflection (𝕜 := ℝ) (K := (ℝ ∙ e)ᗮ)
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton he, pow_one] at h
  exact h

/-- The determinant of an isometry is 1 or -1. -/
lemma abs_det_iso {g : W ≃ₗ[ℝ] W} (hg : g ∈ isoGroup W) :
    |LinearMap.det (g : W →ₗ[ℝ] W)| = 1 := by
  rw [← LinearMap.normDet_eq_abs_det]
  exact LinearIsometry.normDet_eq_one (g.isometryOfInner hg).toLinearIsometry

lemma det_of_idComp {g : W ≃ₗ[ℝ] W} (hg : g ∈ idComp (isoGroup W)) :
    LinearMap.det (g : W →ₗ[ℝ] W) = 1 := by
  have h1 := (isPreconnected_idComp (isoGroup W)).image _ continuous_det_gl.continuousOn
  have h2 : ∀ g ∈ idComp (isoGroup W), LinearMap.det (g : W →ₗ[ℝ] W) ≠ 0 := fun g hg h => by
    have h3 := abs_det_iso (idComp_le _ hg)
    rw [h, abs_zero] at h3
    exact zero_ne_one h3
  rcases (abs_eq zero_le_one).1 (abs_det_iso (idComp_le _ hg)) with h | h
  · exact h
  have h3 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨g', hg', h4⟩ := h1.ordConnected.out ⟨g, hg, h⟩ ⟨1, one_mem _, LinearMap.det_id⟩ h3
  exact (h2 g' hg' h4).elim

/-- `SO(W)` is the identity component of `O(W)` for `dim W ≥ 2`. -/
theorem det_eq_one_iff (hW : 1 < finrank ℝ W) {g : W ≃ₗ[ℝ] W} (hg : g ∈ isoGroup W) :
    LinearMap.det (g : W →ₗ[ℝ] W) = 1 ↔ g ∈ idComp (isoGroup W) := by
  refine ⟨fun h => ?_, det_of_idComp⟩
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq (E := W) zero_le_one
  refine (hypRefl_mul_or hW he hg).resolve_right fun h1 => ?_
  have h2 := det_of_idComp h1
  have h3 : LinearMap.det ((hypRefl e * g : W ≃ₗ[ℝ] W) : W →ₗ[ℝ] W) =
      LinearMap.det (hypRefl e : W →ₗ[ℝ] W) * LinearMap.det (g : W →ₗ[ℝ] W) :=
    LinearMap.det_comp _ _
  rw [h3, h, det_hypRefl (norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero))] at h2
  norm_num at h2

/-- The isometries of determinant `s` form a compact set of operators. -/
lemma isCompact_iso (s : ℝ) : IsCompact {A : W →L[ℝ] W | (∀ x y, ⟪A x, A y⟫ = ⟪x, y⟫) ∧
    A.det = s} := by
  have : ProperSpace (W →L[ℝ] W) := FiniteDimensional.proper ℝ _
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine IsClosed.inter ?_ (isClosed_eq ContinuousLinearMap.continuous_det continuous_const)
    have h : {A : W →L[ℝ] W | ∀ x y, ⟪A x, A y⟫ = ⟪x, y⟫} =
        ⋂ (x : W) (y : W), {A : W →L[ℝ] W | ⟪A x, A y⟫ = ⟪x, y⟫} := by ext; simp
    change IsClosed {A : W →L[ℝ] W | ∀ x y, ⟪A x, A y⟫ = ⟪x, y⟫}
    rw [h]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : W →L[ℝ] W)) (r := 1)).subset fun A hA => ?_
    rw [mem_closedBall_zero_iff]
    refine A.opNorm_le_bound zero_le_one fun x => ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hA.1]

/-- The isometries of determinant 1 and those of determinant -1 form connected sets. -/
lemma isConnected_iso (hW : 1 < finrank ℝ W) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsConnected {g : W ≃ₗ[ℝ] W | g ∈ isoGroup W ∧ LinearMap.det (g : W →ₗ[ℝ] W) = s} := by
  have h1 : IsConnected (idComp (isoGroup W) : Set (W ≃ₗ[ℝ] W)) :=
    ⟨⟨1, one_mem _⟩, isPreconnected_idComp _⟩
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq (E := W) zero_le_one
  have h2 : ∀ g : W ≃ₗ[ℝ] W, LinearMap.det ((hypRefl e * g : W ≃ₗ[ℝ] W) : W →ₗ[ℝ] W) =
      -LinearMap.det (g : W →ₗ[ℝ] W) := fun g => by
    rw [← neg_one_mul, ← det_hypRefl (norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero))]
    exact LinearMap.det_comp _ _
  rcases hs with rfl | rfl
  · convert h1 using 1
    ext g
    exact ⟨fun h => (det_eq_one_iff hW h.1).1 h.2, fun h => ⟨idComp_le _ h, det_of_idComp h⟩⟩
  · convert h1.image _ (continuous_left_mul (hypRefl e)).continuousOn using 1
    ext g
    constructor
    · rintro ⟨h, h3⟩
      have h4 := mul_mem (hypRefl_mem e) h
      refine ⟨hypRefl e * g, (det_eq_one_iff hW h4).1 (by rw [h2, h3, neg_neg]), ?_⟩
      change hypRefl e * (hypRefl e * g) = g
      rw [← mul_assoc, hypRefl_sq, one_mul]
    · rintro ⟨g, h, rfl⟩
      exact ⟨mul_mem (hypRefl_mem e) (idComp_le _ h), by
        change LinearMap.det ((hypRefl e * g : W ≃ₗ[ℝ] W) : W →ₗ[ℝ] W) = -1
        rw [h2, det_of_idComp h]⟩

end Euclidean

/-! ### The two orbits -/

section Carrier

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-- The topology on the trilinear forms: convergence of all values. -/
@[reducible] def triTop (V : Type*) [AddCommGroup V] [Module ℝ V] :
    TopologicalSpace (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  TopologicalSpace.induced (fun F (p : V × V × V) => F p.1 p.2.1 p.2.2) inferInstance

attribute [local instance] triTop

instance : T2Space (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  T2Space.of_injective_continuous (f := fun F (p : V × V × V) => F p.1 p.2.1 p.2.2)
    (fun F G h => by ext x y z; exact congrFun h (x, y, z)) continuous_induced_dom

lemma continuous_tri {X : Type*} [TopologicalSpace X] {f : X → V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} :
    Continuous f ↔ ∀ x y z, Continuous fun t => f t x y z := by
  rw [continuous_induced_rng, continuous_pi_iff]
  exact ⟨fun h x y z => h (x, y, z), fun h p => h p.1 p.2.1 p.2.2⟩

/-- The tensor `d(Ax, Ay, Az)`. -/
def pull (E : EiconalAlgebra ℝ V) (A : V →ₗ[ℝ] V) : E.Tri :=
  LinearMap.mk₂ ℝ (fun x y => E.cTri (A x) (A y) ∘ₗ A) (fun x x' y => by ext; simp)
    (fun a x y => by ext; simp) (fun x y y' => by ext; simp) (fun a x y => by ext; simp)

lemma pull_apply (A : V →ₗ[ℝ] V) (x y z : V) : pull E A x y z = E.c (A x) (A y) (A z) := rfl

lemma pull_inv (g : V ≃ₗ[ℝ] V) : pull E (g⁻¹ : V ≃ₗ[ℝ] V) = triRep E g E.cTri := rfl

lemma continuous_pull [FiniteDimensional ℝ V] {X : Type*} [TopologicalSpace X]
    {f : X → V →ₗ[ℝ] V} (hf : ∀ x, WCont fun t => f t x) : Continuous fun t => pull E (f t) :=
  continuous_tri.2 fun x y z => ((hf x).bilin (hf y) E.mul).form (hf z) E.B

/-- The cubic tensors `g·d` for the isometries `g` of determinant `s`. -/
def markPart (E : EiconalAlgebra ℝ V) (s : ℝ) : Set E.Tri :=
  {F | ∃ g ∈ orth E, LinearMap.det (g : V →ₗ[ℝ] V) = s ∧ triRep E g E.cTri = F}

variable (hE : IsCarrier E)

/-- The inner product `q` on `V`. -/
@[reducible] def IsCarrier.innerCore : InnerProductSpace.Core ℝ V where
  inner x y := E.B x y
  conj_inner_symm x y := E.symm y x
  re_inner_nonneg x := hE.nonneg x
  add_left x y z := by rw [map_add, LinearMap.add_apply]
  smul_left x y r := by rw [map_smul, LinearMap.smul_apply]; rfl
  definite x h := hE.eq_zero h

include hE

/-- `Aut(J)` lies in `SO(V, q)` if `dim V ≠ 8`. -/
theorem IsCarrier.det_aut (hn : finrank ℝ V ≠ 8) {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) :
    LinearMap.det (g : V →ₗ[ℝ] V) = 1 := by
  have := hE.finite
  let _ : NormedAddCommGroup V := hE.innerCore.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore hE.innerCore.toCore
  have h : Aut E ≤ isoGroup V := fun g hg x y => Aut.form hg x y
  exact det_of_idComp (idComp_mono h (hE.aut_le_idComp hn hg))

lemma IsCarrier.det_inv {g : V ≃ₗ[ℝ] V} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : LinearMap.det (g : V →ₗ[ℝ] V) = s) :
    LinearMap.det ((g⁻¹ : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = s := by
  have := hE.finite
  have h1 : LinearMap.det ((g⁻¹ : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) * LinearMap.det (g : V →ₗ[ℝ] V) = 1 := by
    rw [← LinearMap.det_comp]
    have h2 : ((g⁻¹ : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) ∘ₗ (g : V →ₗ[ℝ] V) = LinearMap.id := by
      ext x; exact g.symm_apply_apply x
    rw [h2, LinearMap.det_id]
  rw [h] at h1
  rcases hs with rfl | rfl <;> linarith

/-- The set of the `g·d` with `det g = s = ±1` is compact and connected. -/
lemma IsCarrier.markPart_connected {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsCompact (markPart E s) ∧ IsConnected (markPart E s) := by
  have := hE.finite
  let _ : NormedAddCommGroup V := hE.innerCore.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore hE.innerCore.toCore
  constructor
  · have hc : Continuous fun A : V →L[ℝ] V => pull E (A : V →ₗ[ℝ] V) :=
      continuous_pull fun x φ => (LinearMap.continuous_of_finiteDimensional φ).comp
        (by change Continuous fun A : V →L[ℝ] V => A x; fun_prop)
    convert (isCompact_iso (W := V) s).image hc using 1
    ext F
    constructor
    · rintro ⟨g, hg, h, rfl⟩
      have h1 := hE.det_inv hs h
      exact ⟨LinearMap.toContinuousLinearMap ((g⁻¹ : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V),
        ⟨fun x y => (orth E).inv_mem hg x y, h1⟩, rfl⟩
    · rintro ⟨A, ⟨hA, h⟩, rfl⟩
      have h1 : Function.Injective (A : V →ₗ[ℝ] V) := fun x y hxy => by
        have h2 := hA (x - y) (x - y)
        have h3 : A (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.2 hxy
        rw [h3, inner_zero_left] at h2
        exact sub_eq_zero.1 (inner_self_eq_zero.1 h2.symm)
      let g : V ≃ₗ[ℝ] V := LinearEquiv.ofInjectiveEndo (A : V →ₗ[ℝ] V) h1
      have hg : g ∈ orth E := hA
      have hd : LinearMap.det (g : V →ₗ[ℝ] V) = s := h
      refine ⟨g⁻¹, inv_mem hg, hE.det_inv hs hd, ?_⟩
      rw [← pull_inv, inv_inv]
      rfl
  · have h1 : 1 < finrank ℝ V := by have := hE.three_le; omega
    convert (isConnected_iso (W := V) h1 hs).image (fun g => pull E (g : V →ₗ[ℝ] V))
      (continuous_pull fun x φ => continuous_entry φ x).continuousOn using 1
    ext F
    constructor
    · rintro ⟨g, hg, h, rfl⟩
      exact ⟨g⁻¹, ⟨(orth E).inv_mem hg, hE.det_inv hs h⟩, rfl⟩
    · rintro ⟨g, ⟨hg, h⟩, rfl⟩
      exact ⟨g⁻¹, (orth E).inv_mem hg, hE.det_inv hs h, by rw [← pull_inv, inv_inv]⟩

/-- **Proposition 8.5**, the connected components. For `dim V ≠ 8` the set `𝒜(V,q)` of the cubic
tensors `d'` with `(V,q,d') ≅ (V,q,d)` has exactly two connected components: the orbit of `d` under
`SO(V,q)`, which is the set of the `g·d` with `det g = 1`, and the set of the `g·d` with
`det g = -1`. Both are compact. The stabilizer `Aut(J)` of `d` lies in `SO(V,q)`, so for `n = 26`
the first component is `SO(26)/F₄`. The paper states it for `n = 26`. -/
theorem IsCarrier.markings_components (hn : finrank ℝ V ≠ 8) :
    markings E = markPart E 1 ∪ markPart E (-1) ∧ Disjoint (markPart E 1) (markPart E (-1)) ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 → IsCompact (markPart E s) ∧ IsConnected (markPart E s) ∧
        ∀ F ∈ markPart E s, connectedComponentIn (markings E) F = markPart E s) ∧
      (∀ g ∈ orth E, triRep E g E.cTri = E.cTri ↔ g ∈ Aut E) ∧
      ∀ g ∈ Aut E, LinearMap.det (g : V →ₗ[ℝ] V) = 1 := by
  have := hE.finite
  obtain ⟨h1, h2, -, -⟩ := hE.markings_orbit
  have h3 : markings E = markPart E 1 ∪ markPart E (-1) := by
    rw [h1]
    ext F
    constructor
    · rintro ⟨g, hg, rfl⟩
      let _ : NormedAddCommGroup V := hE.innerCore.toNormedAddCommGroup
      let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore hE.innerCore.toCore
      rcases (abs_eq zero_le_one).1 (abs_det_iso (W := V) (g := g) hg) with h | h
      · exact .inl ⟨g, hg, h, rfl⟩
      · exact .inr ⟨g, hg, h, rfl⟩
    · rintro (⟨g, hg, -, rfl⟩ | ⟨g, hg, -, rfl⟩) <;> exact ⟨g, hg, rfl⟩
  have h4 : Disjoint (markPart E 1) (markPart E (-1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨g, hg, hd, rfl⟩ ⟨h, hh, hd', h5⟩
    have h6 : g⁻¹ * h ∈ Aut E := by
      refine (h2 _ (mul_mem (inv_mem hg) hh)).1 ?_
      rw [map_mul, Module.End.mul_apply, h5, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, Module.End.one_apply]
    have h7 := hE.det_aut hn h6
    have h8 : LinearMap.det ((g⁻¹ * h : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) =
        LinearMap.det ((g⁻¹ : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) * LinearMap.det (h : V →ₗ[ℝ] V) :=
      LinearMap.det_comp _ _
    rw [h8, hE.det_inv (.inl rfl) hd, hd'] at h7
    norm_num at h7
  have h5 : ∀ s t : ℝ, s = 1 ∨ s = -1 → t = 1 ∨ t = -1 →
      markings E = markPart E s ∪ markPart E t → Disjoint (markPart E s) (markPart E t) →
      ∀ F ∈ markPart E s, connectedComponentIn (markings E) F = markPart E s := by
    intro s t hs ht hu hd F hF
    have hs' := hE.markPart_connected hs
    have ht' := hE.markPart_connected ht
    have hsub : markPart E s ⊆ markings E := by rw [hu]; exact Set.subset_union_left
    have hle : connectedComponentIn (markings E) F ⊆ markPart E s ∪ markPart E t := by
      rw [← hu]; exact connectedComponentIn_subset _ _
    refine Set.Subset.antisymm (fun G hG => ?_)
      (hs'.2.isPreconnected.subset_connectedComponentIn hF hsub)
    have hp := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (F := markings E) (x := F)) _ _ hs'.1.isClosed
      ht'.1.isClosed hle ⟨F, mem_connectedComponentIn (hsub hF), hF⟩
    rcases hle hG with h | h
    · exact h
    · obtain ⟨H, -, hH1, hH2⟩ := hp ⟨G, hG, h⟩
      exact (Set.disjoint_left.1 hd hH1 hH2).elim
  refine ⟨h3, h4, fun s hs => ⟨(hE.markPart_connected hs).1, (hE.markPart_connected hs).2, ?_⟩, h2,
    fun g hg => hE.det_aut hn hg⟩
  rcases hs with rfl | rfl
  · exact h5 1 (-1) (.inl rfl) (.inr rfl) h3 h4
  · exact h5 (-1) 1 (.inr rfl) (.inl rfl) (h3.trans (Set.union_comm _ _)) h4.symm

omit hE in
/-- Remark 8.2: for `dim V = 26` the map `-id` lies in `SO(V, q)` and maps `d` to `-d`, so `d` and
`-d` lie in the same component. -/
theorem neg_mem_component (hn : finrank ℝ V = 26) :
    E.cTri ∈ markPart E 1 ∧ -E.cTri ∈ markPart E 1 := by
  refine ⟨⟨1, one_mem _, LinearMap.det_id, by rw [map_one]; rfl⟩,
    ⟨LinearEquiv.neg ℝ, fun x y => by simp, ?_, ?_⟩⟩
  · have h : ((LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = (-1 : ℝ) • LinearMap.id := by
      ext x; simp
    rw [h, LinearMap.det_smul, hn, LinearMap.det_id]
    norm_num
  · ext x y z
    have h : ∀ x : V, (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V).symm x = -x := fun _ => rfl
    rw [triRep_apply, h, h, h]
    simp

end Carrier

end

end Albert27
