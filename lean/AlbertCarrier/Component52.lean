/-
"The Albert-Griess Carrier", the notation `[u]₅₂` of Section 5: the component of a vector in the
`52`-isotypic part.

`F₄` has the topology of a group of linear maps of the Albert algebra, and it is compact. A complex
representation `U` of `F₄` is regarded as a real one (`realRep`), and the assumption that `U` is a
sum of finite-dimensional modules is `IsLocallyFinite (realRep ρ)`: finite-dimensional modules of
the compact group `F₄` are understood to be continuous. `iso52 ρ` is the sum of the images of all
equivariant linear maps from `𝔣₄` to `U`, and `rest52 ρ` is the common kernel of the equivariant
maps from `U` to `𝔣₄`. They are complements (`isCompl52`), and `p52` is the projection. It is the
only equivariant projection onto `iso52 ρ` (`p52_unique`).
-/
import AlbertCarrier.CompactGroup
import AlbertCarrier.HomSpaces
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert Representation
open scoped MonoidAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### `F₄` as a compact topological group -/

/-- An element of `F₄` as a continuous linear map of the Albert algebra. -/
def toCLM (g : F4) : Albert →L[ℝ] Albert :=
  LinearMap.toContinuousLinearMap (g.1 : Albert →ₗ[ℝ] Albert)

@[simp] lemma toCLM_apply (g : F4) (x : Albert) : toCLM g x = g.1 x := rfl

/-- The topology of `F₄` as a set of linear maps of the Albert algebra. -/
instance : TopologicalSpace F4 := TopologicalSpace.induced toCLM inferInstance

lemma continuous_toCLM : Continuous toCLM := continuous_induced_dom

instance : IsTopologicalGroup F4 where
  continuous_mul := continuous_induced_rng.2 <|
    (continuous_toCLM.comp continuous_fst).clm_comp (continuous_toCLM.comp continuous_snd)
  continuous_inv := continuous_induced_rng.2 <| by
    have h : toCLM ∘ (fun g : F4 => g⁻¹) = fun g => ContinuousLinearMap.adjoint (toCLM g) := by
      refine funext fun g => ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, Function.comp_apply, toCLM_apply, toCLM_apply,
        ← F4.inner_map g, F4.apply_inv]
    rw [h]
    exact ContinuousLinearMap.adjoint.continuous.comp continuous_toCLM

instance : CompactSpace F4 := by
  have h : Set.range toCLM = {g : Albert →L[ℝ] Albert | IsAut g ∧ g 0 = 0} := by
    ext g
    refine ⟨?_, fun hg => ?_⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.2, F4.inner_map g⟩, map_zero _⟩
    · have hi : Function.Injective (g : Albert →ₗ[ℝ] Albert) := by
        refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
        have h1 := hg.1.inner_map x x
        rw [show g x = 0 from hx, inner_zero_left] at h1
        exact inner_self_eq_zero.1 h1.symm
      exact ⟨⟨LinearEquiv.ofInjectiveEndo _ hi, hg.1.map_mul⟩, rfl⟩
  refine ⟨(Topology.IsInducing.isCompact_iff (f := toCLM) ⟨rfl⟩).2 ?_⟩
  rw [Set.image_univ, h]
  exact isCompact_aut 0

/-! ### The `52`-isotypic part -/

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- A complex representation as a real one. -/
def realRep {G : Type*} [Monoid G] (ρ : Representation ℂ G U) : Representation ℝ G U where
  toFun g := (ρ g).restrictScalars ℝ
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

@[simp] lemma realRep_apply {G : Type*} [Monoid G] (ρ : Representation ℂ G U) (g : G) (u : U) :
    realRep ρ g u = ρ g u := rfl

variable {ρ : Representation ℂ F4 U}

/-- The product of an equivariant map with a linear map of `U` that commutes with `F₄`. -/
def compMap {W : Type*} [AddCommGroup W] [Module ℝ W] {τ : Representation ℝ F4 W}
    (t : U →ₗ[ℂ] U) (ht : ∀ g u, t (ρ g u) = ρ g (t u)) (f : τ.IntertwiningMap (realRep ρ)) :
    τ.IntertwiningMap (realRep ρ) where
  toLinearMap := t.restrictScalars ℝ ∘ₗ f.toLinearMap
  isIntertwining' g := LinearMap.ext fun x =>
    (congrArg t (f.isIntertwining _ _ g x)).trans (ht g (f x))

/-- A linear map of `U` that commutes with `F₄`, as an equivariant map. -/
def endMap (t : U →ₗ[ℂ] U) (ht : ∀ g u, t (ρ g u) = ρ g (t u)) :
    (realRep ρ).IntertwiningMap (realRep ρ) where
  toLinearMap := t.restrictScalars ℝ
  isIntertwining' g := LinearMap.ext fun u => ht g u

lemma smul_comm_rep (z : ℂ) (g : F4) (u : U) :
    LinearMap.lsmul ℂ U z (ρ g u) = ρ g (LinearMap.lsmul ℂ U z u) := (map_smul (ρ g) z u).symm

variable (ρ)

/-- The `52`-isotypic part of `U`: the sum of the images of the equivariant maps `𝔣₄ → U`. -/
def iso52 : Submodule ℂ U :=
  Submodule.span ℂ {u | ∃ (f : F4.onF.IntertwiningMap (realRep ρ)) (D : f4), u = f D}

/-- The common kernel of the equivariant maps `U → 𝔣₄`. -/
def rest52 : Submodule ℂ U where
  carrier := {u | ∀ f : (realRep ρ).IntertwiningMap F4.onF, f u = 0}
  add_mem' hu hv f := by rw [map_add, hu f, hv f, add_zero]
  zero_mem' f := map_zero f
  smul_mem' z _ hu f := hu (f.comp (endMap (LinearMap.lsmul ℂ U z) (smul_comm_rep z)))

variable {ρ}

lemma mem_iso52 (f : F4.onF.IntertwiningMap (realRep ρ)) (D : f4) : f D ∈ iso52 ρ :=
  Submodule.subset_span ⟨f, D, rfl⟩

/-- A linear map that commutes with `F₄` preserves the `52`-isotypic part. -/
lemma map_iso52 (t : U →ₗ[ℂ] U) (ht : ∀ g u, t (ρ g u) = ρ g (t u)) {u : U} (hu : u ∈ iso52 ρ) :
    t u ∈ iso52 ρ := by
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨f, D, rfl⟩ := hx; exact mem_iso52 (compMap t ht f) D
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx

lemma rho_iso52 (g : F4) {u : U} (hu : u ∈ iso52 ρ) : ρ g u ∈ iso52 ρ := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, D, rfl⟩ := hx
    rw [← realRep_apply, ← f.isIntertwining]
    exact mem_iso52 f _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx

/-- If `U` is a sum of finite-dimensional modules, then it is the direct sum of its `52`-isotypic
part and the common kernel of the equivariant maps to `𝔣₄`. -/
theorem isCompl52 (hU : IsLocallyFinite (realRep ρ)) : IsCompl (iso52 ρ) (rest52 ρ) := by
  have h1 := hU.isSemisimple
  have h2 := irreducible_f4
  have h3 : IsSimpleModule ℝ[F4] F4.onF.asModule :=
    (irreducible_iff_isSimpleModule_asModule _).1 h2
  have h4 := isCompl_isotypicComponent (R := ℝ[F4]) (M := (realRep ρ).asModule)
    (S := F4.onF.asModule)
  -- the isotypic part of the module over the group ring is `iso52`
  let W : Subrepresentation (realRep ρ) :=
    ⟨(iso52 ρ).restrictScalars ℝ, fun g _ hu => rho_iso52 g hu⟩
  have h5 : ∀ u : U, (show (realRep ρ).asModule from u) ∈ isotypicComponent ℝ[F4]
      (realRep ρ).asModule F4.onF.asModule → u ∈ iso52 ρ := by
    have h : isotypicComponent ℝ[F4] (realRep ρ).asModule F4.onF.asModule ≤ W.asSubmodule := by
      refine sSup_le ?_
      rintro m ⟨e⟩ x hx
      have h := mem_iso52 ((IntertwiningMap.equivLinearMapAsModule _ _).symm
        (m.subtype ∘ₗ e.symm.toLinearMap)) (e ⟨x, hx⟩)
      have h' : (m.subtype ∘ₗ e.symm.toLinearMap) (e ⟨x, hx⟩) = x := by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]; rfl
      rw [← h']
      exact h
    exact fun u hu => h hu
  have h6 : ∀ u ∈ iso52 ρ, (show (realRep ρ).asModule from u) ∈ isotypicComponent ℝ[F4]
      (realRep ρ).asModule F4.onF.asModule := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, D, rfl⟩ := hx
      let f' := IntertwiningMap.equivLinearMapAsModule _ _ f
      rcases LinearMap.injective_or_eq_zero f' with hf | hf
      · have h : LinearMap.range f' ≤ isotypicComponent ℝ[F4] (realRep ρ).asModule
            F4.onF.asModule := le_sSup ⟨(LinearEquiv.ofInjective f' hf).symm⟩
        exact h ⟨D, rfl⟩
      · have h : f' D = 0 := by rw [hf]; rfl
        change f' D ∈ _
        rw [h]; exact zero_mem _
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul z x _ hx =>
      have h := Submodule.IsFullyInvariant.isotypicComponent (R := ℝ[F4])
        (M := (realRep ρ).asModule) (S := F4.onF.asModule)
        (IntertwiningMap.equivLinearMapAsModule _ _
          (endMap (LinearMap.lsmul ℂ U z) (smul_comm_rep (ρ := ρ) z)))
      exact h hx
  have h7 : ∀ u : U, (show (realRep ρ).asModule from u) ∈
      (⨅ f : (realRep ρ).asModule →ₗ[ℝ[F4]] F4.onF.asModule, LinearMap.ker f) ↔ u ∈ rest52 ρ :=
    fun u => by
      rw [Submodule.mem_iInf]
      exact ⟨fun h f => h (IntertwiningMap.equivLinearMapAsModule _ _ f),
        fun h f => h ((IntertwiningMap.equivLinearMapAsModule _ _).symm f)⟩
  constructor
  · exact Submodule.disjoint_def.2 fun u hu hu' =>
      Submodule.disjoint_def.1 h4.disjoint u (h6 u hu) ((h7 u).2 hu')
  · refine codisjoint_iff.2 (eq_top_iff.2 fun u _ => ?_)
    have h : (show (realRep ρ).asModule from u) ∈ isotypicComponent ℝ[F4] (realRep ρ).asModule
        F4.onF.asModule ⊔ ⨅ f : (realRep ρ).asModule →ₗ[ℝ[F4]] F4.onF.asModule,
          LinearMap.ker f := by rw [h4.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
    exact Submodule.mem_sup.2 ⟨a, h5 a ha, b, (h7 b).1 hb, hab⟩

/-- `[u]₅₂`, the component of `u` in the `52`-isotypic part. -/
def p52 (hU : IsLocallyFinite (realRep ρ)) : U →ₗ[ℂ] U :=
  (iso52 ρ).projection (rest52 ρ) (isCompl52 hU)

section

variable (hU : IsLocallyFinite (realRep ρ))
include hU

lemma p52_mem (u : U) : p52 hU u ∈ iso52 ρ := Submodule.projection_apply_mem _ u

lemma p52_of_mem {u : U} (hu : u ∈ iso52 ρ) : p52 hU u = u :=
  Submodule.projection_apply_of_mem_left _ hu

/-- An equivariant map to `𝔣₄` depends only on the `52`-component. -/
lemma map_p52 (f : (realRep ρ).IntertwiningMap F4.onF) (u : U) : f (p52 hU u) = f u := by
  have h : u - p52 hU u ∈ rest52 ρ := by
    rw [← Submodule.projection_apply_eq_zero_iff (isCompl52 hU), map_sub]
    exact sub_eq_zero.2 (p52_of_mem hU (p52_mem hU u)).symm
  have h1 := h f
  rw [map_sub, sub_eq_zero] at h1
  exact h1.symm

/-- Two vectors of the `52`-isotypic part are equal if all equivariant maps to `𝔣₄` agree on
them. -/
lemma ext52 {u v : U} (hu : u ∈ iso52 ρ) (hv : v ∈ iso52 ρ)
    (h : ∀ f : (realRep ρ).IntertwiningMap F4.onF, f u = f v) : u = v :=
  sub_eq_zero.1 <| Submodule.disjoint_def.1 (isCompl52 hU).disjoint _ (sub_mem hu hv) fun f => by
    rw [map_sub, h f, sub_self]

/-- The `52`-component commutes with the linear maps that commute with `F₄`. -/
lemma p52_comm (t : U →ₗ[ℂ] U) (ht : ∀ g u, t (ρ g u) = ρ g (t u)) (u : U) :
    p52 hU (t u) = t (p52 hU u) :=
  ext52 hU (p52_mem hU _) (map_iso52 t ht (p52_mem hU _)) fun f => by
    rw [map_p52]
    exact (map_p52 hU (f.comp (endMap t ht)) u).symm

/-- The projection to the `52`-component is equivariant. -/
lemma p52_rho (g : F4) (u : U) : p52 hU (ρ g u) = ρ g (p52 hU u) :=
  ext52 hU (p52_mem hU _) (rho_iso52 g (p52_mem hU _)) fun f => by
    rw [map_p52, ← realRep_apply, ← realRep_apply, f.isIntertwining, f.isIntertwining, map_p52]

/-- `u ↦ [u]₅₂` is the only equivariant projection of `U` onto its `52`-isotypic part. -/
theorem p52_unique (P : U →ₗ[ℂ] U) (hP : ∀ g u, P (ρ g u) = ρ g (P u))
    (h1 : ∀ u, P u ∈ iso52 ρ) (h2 : ∀ u ∈ iso52 ρ, P u = u) : P = p52 hU := by
  refine LinearMap.ext fun u => ?_
  have h3 : P (p52 hU u) = p52 hU (P u) := (p52_comm hU P hP u).symm
  rw [h2 _ (p52_mem hU u), p52_of_mem hU (h1 u)] at h3
  exact h3.symm

end

end

end AlbertCarrier
