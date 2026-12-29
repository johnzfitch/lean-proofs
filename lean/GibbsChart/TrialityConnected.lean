/-
"Softmax Beyond the Simplex", Corollary 9.22: the subgroup of `Aut(H₃(𝕆))` that fixes an ordered
Jordan frame pointwise is path connected. With `Albert.stabilizer_double_cover` it is a connected
double cover of `SO(8)`.

The stabilizer of the diagonal frame is the group of the triality triples. For an octonion `u` of
norm one the maps `x ↦ u x u`, `y ↦ conj u y`, `z ↦ z conj u` form a triple, and `u` moves on the
sphere `S⁷`, which is path connected. So these triples are joined to the triple `(id, id, id)` of
`u = 1` by a path in the stabilizer. The triples that are joined to the identity form a subgroup
that is closed under the conjugation with `x ↦ conj x`. The first members of the triples of the
unit octonions and of their conjugates are the products of two reflections, and the reflections
generate the orthogonal group. So over every element of `SO(8)` there is a triple that is joined to
the identity. The other triple over the same element differs by `(id, -id, -id)`, the triple of
`u = -1`. An arbitrary frame is the image of the diagonal frame under an automorphism.
-/
import GibbsChart.TrialityCover
import GibbsChart.FrameTransitive
import Mathlib.Analysis.Normed.Module.Connected

namespace GibbsChart

open scoped InnerProductSpace Pointwise
open Finset Module Albert
open EiconalAlgebra (Oct)

/-! ### The stabilizer of a frame -/

section Stab

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The pointwise stabilizer of an ordered Jordan frame in `Aut(J)`. -/
def Frame.stab (F : Frame J ι) : Subgroup (JAut J) where
  carrier := {g | ∀ i, g.1 (F.c i) = F.c i}
  one_mem' := fun _ => rfl
  mul_mem' := fun {g h} hg hh i => by rw [JAut.coe_mul_apply, hh, hg]
  inv_mem' := fun {g} hg i => by
    have h := g.coe_inv_apply (F.c i)
    rwa [hg] at h

/-- The stabilizer of a frame as a set of operators on `J`. -/
def Frame.stabSet (F : Frame J ι) : Set (J →L[ℝ] J) := {A | ∃ g ∈ F.stab, ∀ x, A x = g.1 x}

lemma Frame.stab_reindex (F : Frame J ι) (s : κ ≃ ι) : (F.reindex s).stab = F.stab := by
  ext g
  refine ⟨fun h i => ?_, fun h k => h (s k)⟩
  have := h (s.symm i)
  rwa [Frame.reindex_c, s.apply_symm_apply] at this

lemma Frame.stabSet_mul (F : Frame J ι) : F.stabSet * F.stabSet ⊆ F.stabSet := by
  rintro _ ⟨A, ⟨g, hg, hA⟩, B, ⟨h, hh, hB⟩, rfl⟩
  exact ⟨g * h, mul_mem hg hh, fun x => by rw [mul_apply_eq_comp, hB, hA]; rfl⟩

lemma Frame.one_mem_stabSet (F : Frame J ι) : 1 ∈ F.stabSet := ⟨1, one_mem _, fun _ => rfl⟩

variable [FiniteDimensional ℝ J]

/-- The stabilizer of the image of a frame under `g` is the conjugate by `g` of the stabilizer of
the frame. -/
lemma Frame.stabSet_map (F : Frame J ι) (g : JAut J) :
    (F.map g).stabSet = (fun B => g.clm * B * g⁻¹.clm) '' F.stabSet := by
  ext A
  constructor
  · rintro ⟨h, hh, hA⟩
    refine ⟨(g⁻¹ * h * g).clm, ⟨g⁻¹ * h * g, fun i => ?_, fun _ => rfl⟩,
      ContinuousLinearMap.ext fun x => ?_⟩
    · have := hh i
      rw [Frame.map_c] at this
      rw [JAut.coe_mul_apply, JAut.coe_mul_apply, this, JAut.coe_inv_apply]
    · change g.1 ((g⁻¹ * h * g).1 (g⁻¹.1 x)) = A x
      rw [JAut.coe_mul_apply, JAut.coe_mul_apply, JAut.coe_apply_inv, JAut.coe_apply_inv, hA]
  · rintro ⟨B, ⟨h, hh, hB⟩, rfl⟩
    refine ⟨g * h * g⁻¹, fun i => ?_, fun x => ?_⟩
    · rw [Frame.map_c, JAut.coe_mul_apply, JAut.coe_mul_apply, JAut.coe_inv_apply, hh i]
    · change g.1 (B (g⁻¹.1 x)) = _
      rw [hB]; rfl

end Stab

/-! ### Operators that act on the entries -/

lemma Albert.forall_mk {P : Albert → Prop} (h : ∀ a b c x₁ x₂ x₃, P (mk a b c x₁ x₂ x₃))
    (X : Albert) : P X := by
  rw [eta X]; exact h ..

lemma Albert.coordEquiv_mk (a b c : ℝ) (x₁ x₂ x₃ : Oct ℝ) :
    coordEquiv (mk a b c x₁ x₂ x₃) = (a, b, c, x₁, x₂, x₃) :=
  coordEquiv.apply_symm_apply (a, b, c, x₁, x₂, x₃)

/-- The operator on `H₃(𝕆)` that fixes the diagonal and acts on the entries at the places
`(2, 3)`, `(3, 1)`, `(1, 2)` by `α₁`, `α₂`, `α₃`. -/
noncomputable def Albert.entryMap (α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ) : Albert →ₗ[ℝ] Albert :=
  coordEquiv.symm.toLinearMap ∘ₗ
    (LinearMap.id.prodMap (LinearMap.id.prodMap (LinearMap.id.prodMap
      (α₁.prodMap (α₂.prodMap α₃))))) ∘ₗ coordEquiv.toLinearMap

lemma Albert.entryMap_mk (α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ) (a b c : ℝ) (x₁ x₂ x₃ : Oct ℝ) :
    entryMap α₁ α₂ α₃ (mk a b c x₁ x₂ x₃) = mk a b c (α₁ x₁) (α₂ x₂) (α₃ x₃) := by
  change coordEquiv.symm (LinearMap.prodMap _ _ (coordEquiv (mk a b c x₁ x₂ x₃))) = _
  rw [coordEquiv_mk]
  rfl

/-- The involution of `H₃(𝕆)` that conjugates the three entries and exchanges the last two. -/
noncomputable def Albert.swapStar : Albert →ₗ[ℝ] Albert :=
  coordEquiv.symm.toLinearMap ∘ₗ
    (LinearMap.id.prodMap (LinearMap.id.prodMap (LinearMap.id.prodMap
      (octStar.prodMap ((octStar ∘ₗ LinearMap.snd ℝ _ _).prod
        (octStar ∘ₗ LinearMap.fst ℝ _ _)))))) ∘ₗ coordEquiv.toLinearMap

lemma Albert.swapStar_mk (a b c : ℝ) (x₁ x₂ x₃ : Oct ℝ) :
    swapStar (mk a b c x₁ x₂ x₃) = mk a b c (star x₁) (star x₃) (star x₂) := by
  change coordEquiv.symm (LinearMap.prodMap _ _ (coordEquiv (mk a b c x₁ x₂ x₃))) = _
  rw [coordEquiv_mk]
  rfl

/-- `entryMap` as a continuous linear map. -/
noncomputable def Albert.entryCLM (α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ) : Albert →L[ℝ] Albert :=
  LinearMap.toContinuousLinearMap (entryMap α₁ α₂ α₃)

lemma Albert.entryCLM_mk (α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ) (a b c : ℝ) (x₁ x₂ x₃ : Oct ℝ) :
    entryCLM α₁ α₂ α₃ (mk a b c x₁ x₂ x₃) = mk a b c (α₁ x₁) (α₂ x₂) (α₃ x₃) :=
  entryMap_mk ..

lemma Albert.entryCLM_one : entryCLM .id .id .id = 1 :=
  ContinuousLinearMap.ext (forall_mk fun _ _ _ _ _ _ => entryCLM_mk ..)

lemma Albert.entryCLM_mul (α₁ α₂ α₃ β₁ β₂ β₃ : Oct ℝ →ₗ[ℝ] Oct ℝ) :
    entryCLM (α₁ ∘ₗ β₁) (α₂ ∘ₗ β₂) (α₃ ∘ₗ β₃) = entryCLM α₁ α₂ α₃ * entryCLM β₁ β₂ β₃ :=
  ContinuousLinearMap.ext (forall_mk fun a b c x₁ x₂ x₃ => by
    rw [mul_apply_eq_comp, entryCLM_mk, entryCLM_mk, entryCLM_mk]; rfl)

lemma Albert.entryCLM_conj (α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ) :
    LinearMap.toContinuousLinearMap swapStar * entryCLM α₁ α₂ α₃ *
      LinearMap.toContinuousLinearMap swapStar =
        entryCLM (octStar ∘ₗ α₁ ∘ₗ octStar) (octStar ∘ₗ α₃ ∘ₗ octStar)
          (octStar ∘ₗ α₂ ∘ₗ octStar) :=
  ContinuousLinearMap.ext (forall_mk fun a b c x₁ x₂ x₃ => by
    change swapStar (entryCLM α₁ α₂ α₃ (swapStar (mk a b c x₁ x₂ x₃))) = _
    rw [swapStar_mk, entryCLM_mk, swapStar_mk, entryCLM_mk]; rfl)

/-- The operators of the stabilizer of the diagonal frame are those of the triality triples. -/
lemma Albert.mem_stabSet_iff {A : Albert →L[ℝ] Albert} : A ∈ diagFrame.stabSet ↔
    ∃ α₁ α₂ α₃, IsTriality α₁ α₂ α₃ ∧ A = entryCLM α₁ α₂ α₃ := by
  constructor
  · rintro ⟨g, hg, hA⟩
    obtain ⟨α₁, α₂, α₃, h, h'⟩ := (stabilizer_iff g.1).1 ⟨g.2, hg⟩
    exact ⟨α₁, α₂, α₃, h, ContinuousLinearMap.ext (forall_mk fun a b c x₁ x₂ x₃ => by
      rw [hA, h', entryCLM_mk])⟩
  · rintro ⟨α₁, α₂, α₃, h, rfl⟩
    obtain ⟨g, hg, -⟩ := existsUnique_of_triality h
    exact ⟨g, ((stabilizer_iff g.1).2 ⟨α₁, α₂, α₃, h, hg⟩).2, forall_mk fun a b c x₁ x₂ x₃ => by
      rw [entryCLM_mk, hg]⟩

/-! ### An induction principle for the triples -/

/-- Let `P` be a property of triples of maps that holds for `(id, id, id)` and for the triples
`(x ↦ u x u, y ↦ conj u y, z ↦ z conj u)` of the unit octonions, and that is preserved by
products and by the conjugation with `x ↦ conj x` that exchanges the last two members. Then for
every isometry `α` of `𝕆`, `P` holds for a triple with first member `α` or `x ↦ -α (conj x)`. -/
lemma Albert.triple_induction
    {P : (Oct ℝ →ₗ[ℝ] Oct ℝ) → (Oct ℝ →ₗ[ℝ] Oct ℝ) → (Oct ℝ →ₗ[ℝ] Oct ℝ) → Prop}
    (hone : P .id .id .id)
    (hunit : ∀ u, Oct.form ℝ u u = 1 →
      P (-(octRefl u ∘ₗ octStar)) (octLs u) (octStar ∘ₗ octL u ∘ₗ octStar))
    (hcomp : ∀ {α₁ α₂ α₃ β₁ β₂ β₃}, P α₁ α₂ α₃ → P β₁ β₂ β₃ →
      P (α₁ ∘ₗ β₁) (α₂ ∘ₗ β₂) (α₃ ∘ₗ β₃))
    (hconj : ∀ {α₁ α₂ α₃}, P α₁ α₂ α₃ →
      P (octStar ∘ₗ α₁ ∘ₗ octStar) (octStar ∘ₗ α₃ ∘ₗ octStar) (octStar ∘ₗ α₂ ∘ₗ octStar))
    {α : Oct ℝ →ₗ[ℝ] Oct ℝ} (hα : ∀ x y, Oct.form ℝ (α x) (α y) = Oct.form ℝ x y) :
    (∃ α₂ α₃, P α α₂ α₃) ∨ ∃ α₂ α₃, P (-(α ∘ₗ octStar)) α₂ α₃ := by
  -- one more reflection
  have step : ∀ (β : Oct ℝ →ₗ[ℝ] Oct ℝ) (u : Oct ℝ), Oct.form ℝ u u = 1 →
      ((∃ α₂ α₃, P β α₂ α₃) ∨ ∃ α₂ α₃, P (-(β ∘ₗ octStar)) α₂ α₃) →
        (∃ α₂ α₃, P (octRefl u ∘ₗ β) α₂ α₃) ∨
          ∃ α₂ α₃, P (-((octRefl u ∘ₗ β) ∘ₗ octStar)) α₂ α₃ := by
    rintro β u hu (⟨α₂, α₃, h⟩ | ⟨α₂, α₃, h⟩)
    · have h1 := hcomp (hunit u hu) (hconj h)
      have h2 : -((octRefl u ∘ₗ β) ∘ₗ octStar) =
          (-(octRefl u ∘ₗ octStar)) ∘ₗ octStar ∘ₗ β ∘ₗ octStar := LinearMap.ext fun x => by
        change -(octRefl u (β (star x))) = -(octRefl u (star (star (β (star x)))))
        rw [Oct.star_star']
      exact .inr ⟨_, _, h2 ▸ h1⟩
    · have h1 := hcomp (hunit u hu) (hconj h)
      have h2 : octRefl u ∘ₗ β = (-(octRefl u ∘ₗ octStar)) ∘ₗ octStar ∘ₗ
          (-(β ∘ₗ octStar)) ∘ₗ octStar := LinearMap.ext fun x => by
        change octRefl u (β x) = -(octRefl u (star (star (-(β (star (star x)))))))
        rw [Oct.star_star', Oct.star_star', map_neg, neg_neg]
      exact .inl ⟨_, _, h2 ▸ h1⟩
  let e : Oct ℝ ≃ₗ[ℝ] Oct ℝ := .ofInjectiveEndo α (injective_of_iso hα)
  let φ : EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8) :=
    ((octEucl.trans e).trans octEucl.symm).isometryOfInner fun x y => by
      rw [← octEucl_form]
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      exact (hα _ _).trans (octEucl_form x y)
  have hφ : ∀ x, octEucl (φ x) = α (octEucl x) := fun x =>
    octEucl.apply_symm_apply (α (octEucl x))
  obtain ⟨l, -, hl⟩ := φ.reflections_generate_dim
  have key : ∀ (l : List (EuclideanSpace ℝ (Fin 8))) (β : Oct ℝ →ₗ[ℝ] Oct ℝ),
      (∀ x, octEucl ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod x) = β (octEucl x)) →
        (∃ α₂ α₃, P β α₂ α₃) ∨ ∃ α₂ α₃, P (-(β ∘ₗ octStar)) α₂ α₃ := by
    intro l
    induction l with
    | nil =>
      intro β hβ
      have : β = .id := LinearMap.ext fun x => by
        obtain ⟨y, rfl⟩ := octEucl.surjective x
        exact (hβ y).symm
      exact .inl ⟨.id, .id, this ▸ hone⟩
    | cons v l ih =>
      intro β hβ
      let γ : Oct ℝ →ₗ[ℝ] Oct ℝ := octEucl.toLinearMap ∘ₗ
        (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod.toLinearEquiv.toLinearMap ∘ₗ
          octEucl.symm.toLinearMap
      have hγ : ∀ x, octEucl ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod x) = γ (octEucl x) :=
        fun x => by
          change _ = octEucl ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod
            (octEucl.symm (octEucl x)))
          rw [LinearEquiv.symm_apply_apply]
      have h1 : ∀ x, β (octEucl x) = octEucl ((ℝ ∙ v)ᗮ.reflection
          ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod x)) := fun x => by
        rw [← hβ, List.map_cons, List.prod_cons]; rfl
      rcases eq_or_ne v 0 with rfl | hv
      · refine ih β fun x => ?_
        rw [h1]
        congr 1
        exact ((Submodule.reflection_eq_self_iff _).2 (by simp)).symm
      · obtain ⟨u, hu, h2⟩ := octEucl_reflection v hv
        have : β = octRefl u ∘ₗ γ := LinearMap.ext fun x => by
          obtain ⟨y, rfl⟩ := octEucl.surjective x
          rw [h1, h2, hγ]; rfl
        rw [this]
        exact step γ u hu (ih γ hγ)
  exact key l α fun x => by rw [← hl, hφ]

/-- An induction principle for the triality triples. Let `P` be a property of triality triples
that holds for `(id, id, id)` and for the triples `(x ↦ u x u, y ↦ conj u y, z ↦ z conj u)` of the
unit octonions, and that is preserved by products and by the conjugation with `x ↦ conj x` that
exchanges the last two members. Then `P` holds for all triality triples. -/
theorem Albert.IsTriality.induction
    {P : (Oct ℝ →ₗ[ℝ] Oct ℝ) → (Oct ℝ →ₗ[ℝ] Oct ℝ) → (Oct ℝ →ₗ[ℝ] Oct ℝ) → Prop}
    (hP : ∀ {α₁ α₂ α₃}, P α₁ α₂ α₃ → IsTriality α₁ α₂ α₃)
    (hone : P .id .id .id)
    (hunit : ∀ u, Oct.form ℝ u u = 1 →
      P (-(octRefl u ∘ₗ octStar)) (octLs u) (octStar ∘ₗ octL u ∘ₗ octStar))
    (hcomp : ∀ {α₁ α₂ α₃ β₁ β₂ β₃}, P α₁ α₂ α₃ → P β₁ β₂ β₃ →
      P (α₁ ∘ₗ β₁) (α₂ ∘ₗ β₂) (α₃ ∘ₗ β₃))
    (hconj : ∀ {α₁ α₂ α₃}, P α₁ α₂ α₃ →
      P (octStar ∘ₗ α₁ ∘ₗ octStar) (octStar ∘ₗ α₃ ∘ₗ octStar) (octStar ∘ₗ α₂ ∘ₗ octStar))
    {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : IsTriality α₁ α₂ α₃) : P α₁ α₂ α₃ := by
  obtain ⟨β₂, β₃, hβ⟩ := (triple_induction hone hunit hcomp hconj h.iso₁).resolve_right
    fun ⟨_, _, h'⟩ => by
      have h1 := (hP h').det₁
      rw [← neg_one_smul ℝ, LinearMap.det_smul, Oct.finrank_eq, LinearMap.det_comp, h.det₁,
        det_octStar] at h1
      norm_num at h1
  rcases (hP hβ).eq_or_neg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hβ
  · -- the triple of the octonion `-1` is `(id, -id, -id)`
    have hu : Oct.form ℝ (-1 : Oct ℝ) (-1) = 1 := by
      rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, EiconalAlgebra.Herm3.form_one_one]
    have h1 := hcomp hβ (hunit (-1) hu)
    have h2 : α₁ ∘ₗ (-(octRefl (-1) ∘ₗ octStar)) = α₁ := by
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, octRefl_apply,
        octStar_apply, neg_sub]
      congr 1
      have h5 := Oct.mul_star_add x 1
      rw [Oct.star_one', Oct.mul_one', Oct.one_mul'] at h5
      rw [map_neg, LinearMap.neg_apply, smul_neg, mul_neg, neg_smul, neg_neg, Oct.form_symm,
        ← oct_form_star, Oct.star_star', Oct.star_one', ← h5, add_sub_cancel_right]
    have h3 : β₂ ∘ₗ octLs (-1) = -β₂ := LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, octLs_apply, star_neg, Oct.star_one', neg_mul, Oct.one_mul',
        map_neg]; rfl
    have h4 : β₃ ∘ₗ (octStar ∘ₗ octL (-1) ∘ₗ octStar) = -β₃ := LinearMap.ext fun x => by
      change β₃ (star (-1 * star x)) = -β₃ x
      rw [neg_mul, Oct.one_mul', star_neg, Oct.star_star', map_neg]
    rwa [h2, h3, h4] at h1

/-! ### Paths in the stabilizer -/

/-- The triality triples whose operator is joined to the identity by a path in the stabilizer of
the diagonal frame. -/
def Albert.JoinedTriple (α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ) : Prop :=
  IsTriality α₁ α₂ α₃ ∧ JoinedIn diagFrame.stabSet 1 (entryCLM α₁ α₂ α₃)

lemma Albert.JoinedTriple.comp {α₁ α₂ α₃ β₁ β₂ β₃ : Oct ℝ →ₗ[ℝ] Oct ℝ}
    (h : JoinedTriple α₁ α₂ α₃) (h' : JoinedTriple β₁ β₂ β₃) :
    JoinedTriple (α₁ ∘ₗ β₁) (α₂ ∘ₗ β₂) (α₃ ∘ₗ β₃) := by
  refine ⟨h.1.comp h'.1, ?_⟩
  have h1 := (h.2.mul h'.2).mono diagFrame.stabSet_mul
  rwa [one_mul, ← entryCLM_mul] at h1

lemma Albert.JoinedTriple.conj {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : JoinedTriple α₁ α₂ α₃) :
    JoinedTriple (octStar ∘ₗ α₁ ∘ₗ octStar) (octStar ∘ₗ α₃ ∘ₗ octStar)
      (octStar ∘ₗ α₂ ∘ₗ octStar) := by
  refine ⟨h.1.conj, ?_⟩
  let K : Albert →L[ℝ] Albert := LinearMap.toContinuousLinearMap swapStar
  have hf : Continuous fun B : Albert →L[ℝ] Albert => K * B * K :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h1 := h.2.map hf.continuousOn
  have h2 : K * 1 * K = 1 := by
    rw [mul_one]
    exact ContinuousLinearMap.ext (forall_mk fun a b c x₁ x₂ x₃ => by
      change swapStar (swapStar (mk a b c x₁ x₂ x₃)) = _
      rw [swapStar_mk, swapStar_mk, Oct.star_star', Oct.star_star', Oct.star_star']; rfl)
  rw [h2, entryCLM_conj] at h1
  refine h1.mono ?_
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨β₁, β₂, β₃, hβ, rfl⟩ := mem_stabSet_iff.1 hB
  exact mem_stabSet_iff.2 ⟨_, _, _, hβ.conj, entryCLM_conj ..⟩

/-- The operators of the triples of the octonions `u`, as a function of the coordinates of `u`. -/
noncomputable def Albert.unitCLM (w : EuclideanSpace ℝ (Fin 8)) : Albert →L[ℝ] Albert :=
  entryCLM (-(octRefl (octEucl w) ∘ₗ octStar)) (octLs (octEucl w))
    (octStar ∘ₗ octL (octEucl w) ∘ₗ octStar)

lemma Albert.continuous_unitCLM : Continuous unitCLM := by
  refine continuous_clm_apply.2 (forall_mk fun a b c x₁ x₂ x₃ => ?_)
  let φ : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] ℝ := (Oct.form ℝ).flip (star x₁) ∘ₗ octEucl.toLinearMap
  let ψ₁ : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] Albert := ent₁ ∘ₗ octEucl.toLinearMap
  let ψ₂ : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] Albert := ent₂ ∘ₗ octLs.flip x₂ ∘ₗ octEucl.toLinearMap
  let ψ₃ : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] Albert :=
    ent₃ ∘ₗ octStar ∘ₗ octL.flip (star x₃) ∘ₗ octEucl.toLinearMap
  have key : ∀ w, unitCLM w (mk a b c x₁ x₂ x₃) =
      dg ![a, b, c] + ((2 * φ w) • ψ₁ w - ent₁ (star x₁)) + ψ₂ w + ψ₃ w := fun w => by
    have h : (-(octRefl (octEucl w) ∘ₗ octStar)) x₁ = (2 * φ w) • octEucl w - star x₁ := by
      rw [LinearMap.neg_apply, LinearMap.comp_apply, octRefl_apply, octStar_apply, neg_sub]; rfl
    rw [unitCLM, entryCLM_mk, mk_split, h, map_sub, map_smul]
    rfl
  simp only [key]
  have h1 := LinearMap.continuous_of_finiteDimensional φ
  have h2 := LinearMap.continuous_of_finiteDimensional ψ₁
  have h3 := LinearMap.continuous_of_finiteDimensional ψ₂
  have h4 := LinearMap.continuous_of_finiteDimensional ψ₃
  exact ((continuous_const.add (((continuous_const.mul h1).smul h2).sub continuous_const)).add
    h3).add h4

lemma Albert.joinedTriple_unit {u : Oct ℝ} (hu : Oct.form ℝ u u = 1) :
    JoinedTriple (-(octRefl u ∘ₗ octStar)) (octLs u) (octStar ∘ₗ octL u ∘ₗ octStar) := by
  refine ⟨isTriality_unit hu, ?_⟩
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 8)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hS := isPathConnected_sphere hr (0 : EuclideanSpace ℝ (Fin 8)) zero_le_one
  have hm : ∀ w : EuclideanSpace ℝ (Fin 8), w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1 ↔
      Oct.form ℝ (octEucl w) (octEucl w) = 1 := fun w => by
    rw [mem_sphere_zero_iff_norm, octEucl_form, real_inner_self_eq_norm_sq]
    exact ⟨fun h => by rw [h, one_pow], fun h => by
      have := pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero |>.1 h
      exact this⟩
  have h1 : Oct.form ℝ (octEucl (octEucl.symm 1)) (octEucl (octEucl.symm 1)) = 1 := by
    rw [LinearEquiv.apply_symm_apply, EiconalAlgebra.Herm3.form_one_one]
  have h2 : Oct.form ℝ (octEucl (octEucl.symm u)) (octEucl (octEucl.symm u)) = 1 := by
    rw [LinearEquiv.apply_symm_apply, hu]
  have h3 := (hS.joinedIn _ ((hm _).2 h1) _ ((hm _).2 h2)).map continuous_unitCLM.continuousOn
  have h4 : unitCLM (octEucl.symm 1) = 1 := by
    rw [unitCLM, LinearEquiv.apply_symm_apply, ← entryCLM_one]
    congr 1
    · refine LinearMap.ext fun x => ?_
      rw [LinearMap.neg_apply, LinearMap.comp_apply, octRefl_apply, octStar_apply, neg_sub,
        LinearMap.id_apply]
      have h5 := Oct.mul_star_add x 1
      rw [Oct.star_one', Oct.mul_one', Oct.one_mul'] at h5
      rw [Oct.form_symm, ← oct_form_star, Oct.star_star', Oct.star_one', ← h5, add_sub_cancel_right]
    · exact LinearMap.ext fun x => by rw [octLs_apply, Oct.star_one', Oct.one_mul']; rfl
    · exact LinearMap.ext fun x => by
        change star (1 * star x) = x
        rw [Oct.one_mul', Oct.star_star']
  have h5 : unitCLM (octEucl.symm u) = entryCLM (-(octRefl u ∘ₗ octStar)) (octLs u)
      (octStar ∘ₗ octL u ∘ₗ octStar) := by rw [unitCLM, LinearEquiv.apply_symm_apply]
  rw [h4, h5] at h3
  refine h3.mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact mem_stabSet_iff.2 ⟨_, _, _, isTriality_unit ((hm w).1 hw), rfl⟩

/-- Corollary 9.22: the pointwise stabilizer of the diagonal frame of `H₃(𝕆)` in `Aut(H₃(𝕆))` is
path connected. -/
theorem Albert.isPathConnected_stabSet_diag : IsPathConnected diagFrame.stabSet := by
  refine ⟨1, diagFrame.one_mem_stabSet, fun {A} hA => ?_⟩
  obtain ⟨α₁, α₂, α₃, h, rfl⟩ := mem_stabSet_iff.1 hA
  have hone : JoinedTriple .id .id .id :=
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun x y => by
      simp only [LinearMap.id_apply]; rw [Oct.star_star']⟩,
      by rw [entryCLM_one]; exact JoinedIn.refl diagFrame.one_mem_stabSet⟩
  exact (h.induction (P := JoinedTriple) (fun h => h.1) hone (fun u hu => joinedTriple_unit hu)
    (fun h h' => h.comp h') fun h => h.conj).2

/-- **Corollary 9.22.** The subgroup of `Aut(H₃(𝕆))` that fixes an ordered Jordan frame pointwise
is path connected. With `Albert.stabilizer_double_cover` it is a connected double cover of
`SO(8)`. -/
theorem Albert.isPathConnected_stabSet {ι : Type*} [Fintype ι] (F : Frame Albert ι) :
    IsPathConnected F.stabSet := by
  let u : Fin 3 ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_eq_rank F, rank_eq])
  obtain ⟨g, hg⟩ := isSimple.frameTransitive.exists_map diagFrame (F.reindex u)
  have h1 : F.stabSet = (F.reindex u).stabSet := by
    rw [Frame.stabSet, Frame.stabSet, Frame.stab_reindex]
  rw [h1, ← hg, Frame.stabSet_map]
  exact isPathConnected_stabSet_diag.image
    ((continuous_const.mul continuous_id).mul continuous_const)

end GibbsChart
