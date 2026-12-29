/-
Proposition 5.1, Remark 2.1 and Definition 5.2 of "A Mapping Calculus for the Hyperbolic Atlas":
the ladder `ℍ² → ℍ³ → …` has no cocone, so no colimit, and its colimit in the ind-completion is
the ladder itself.

The proof is the paper's. `𝔰𝔬(n,1)` is simple and has dimension `n (n + 1) / 2`, so for large `n`
every homomorphism from it into a fixed finite-dimensional Lie algebra is zero. In the category
`SymPair` of all homomorphisms of pairs this says that every cocone on the ladder is zero.

A morphism of `ℋ` is a map of pairs whose map `X → Y` is a totally geodesic embedding (Section
2.2), so it is not constant. `no_cocone_of_not_isConst` is Proposition 5.1 for every category with
these two properties. `no_cocone` is more general: it only asks that the arrows out of the ladder
induce homomorphisms that are not zero. `Emb` is a category with the two properties, and there is no
hypothesis left. The families M3 and M7 do not consist of nonconstant maps of pairs, see
`hom_to_sphere_eq_zero` and `eq_zero_of_sl2`, so they are outside of these statements.
-/
import AtlasMapping.Pairs
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

namespace AtlasMapping

open Matrix Module CategoryTheory Limits
open LieAlgebra.Orthogonal (so so')

/-! ### The Lie algebras -/

/-- If `n (n + 1) / 2 > dim 𝔤` and `n ≥ 2`, every homomorphism `𝔰𝔬(n,1) → 𝔤` is zero. -/
theorem eq_zero_of_finrank_lt {n : ℕ} (hn : 2 ≤ n) {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (h : finrank ℝ 𝔤 < n * (n + 1) / 2) (f : so1 n →ₗ⁅ℝ⁆ 𝔤) : f = 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  by_contra hf
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap)
    (injective_of_ne_zero f hf)
  rw [finrank_so1] at h1
  omega

/-- No finite-dimensional real Lie algebra has nonzero homomorphisms from `𝔰𝔬(n,1)` for all `n`. -/
theorem eventually_zero (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] :
    ∃ N, ∀ n ≥ N, ∀ f : so1 n →ₗ⁅ℝ⁆ 𝔤, f = 0 := by
  refine ⟨finrank ℝ 𝔤 + 2, fun n hn f => eq_zero_of_finrank_lt (by omega) ?_ f⟩
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le two_pos]
  nlinarith

/-! ### Cocones on the ladder -/

/-- In the category of all homomorphisms of symmetric pairs, every cocone on the ladder consists of
zero maps. -/
theorem cocone_eq_zero (c : Cocone ladder) (k : ℕ) : (c.ι.app k).toLie = 0 := by
  obtain ⟨N, hN⟩ := eventually_zero c.pt.alg
  have h1 : (c.ι.app (max k N)).toLie = 0 :=
    hN (max k N + 2) (by omega) (c.ι.app (max k N)).toLie
  have h2 := c.w (homOfLE (le_max_left k N))
  refine LieHom.ext fun x => ?_
  rw [← h2, SymPair.comp_toLie, h1]
  rfl

/-- So every map of such a cocone is constant. -/
theorem cocone_isConst (c : Cocone ladder) (k : ℕ) : SymPair.IsConst (c.ι.app k) :=
  SymPair.isConst_of_eq_zero (cocone_eq_zero c k)

/-- **Proposition 5.1, first sentence**, in the form in which the paper proves it. Let `C` be a
category with a functor `L` to symmetric pairs, and `F` a ladder in `C` that lies over
`ℍ² → ℍ³ → …`. If every arrow out of a space of the ladder induces a nonzero homomorphism of Lie
algebras (hypothesis `h`, the paper's "hence a nontrivial homomorphism"), then the ladder has no
cocone. -/
theorem no_cocone {C : Type*} [Category C] (L : C ⥤ SymPair) (F : ℕ ⥤ C) (e : F ⋙ L ≅ ladder)
    (h : ∀ (k : ℕ) (Y : C) (φ : F.obj k ⟶ Y), (L.map φ).toLie ≠ 0) : IsEmpty (Cocone F) := by
  refine ⟨fun c => ?_⟩
  let c' : Cocone ladder := (Cocone.precompose e.inv).obj (L.mapCocone c)
  have h1 : (e.inv.app 0 ≫ L.map (c.ι.app 0)).toLie = 0 := cocone_eq_zero c' 0
  refine h 0 _ (c.ι.app 0) (LieHom.ext fun x => ?_)
  have h2 : (L.map (c.ι.app 0)) = e.hom.app 0 ≫ e.inv.app 0 ≫ L.map (c.ι.app 0) := by simp
  rw [h2, SymPair.comp_toLie, h1]
  rfl

/-- **Proposition 5.1**, first sentence, under the hypothesis `h` of `no_cocone`: the ladder has no
colimit in `C`. -/
theorem no_colimit {C : Type*} [Category C] (L : C ⥤ SymPair) (F : ℕ ⥤ C) (e : F ⋙ L ≅ ladder)
    (h : ∀ (k : ℕ) (Y : C) (φ : F.obj k ⟶ Y), (L.map φ).toLie ≠ 0) : ¬HasColimit F :=
  fun _ => (no_cocone L F e h).false (colimit.cocone F)

/-- **Remark 2.1**, under the hypothesis `h` of `no_cocone`: `C` has no terminal object. -/
theorem no_terminal {C : Type*} [Category C] (L : C ⥤ SymPair) (F : ℕ ⥤ C) (e : F ⋙ L ≅ ladder)
    (h : ∀ (k : ℕ) (Y : C) (φ : F.obj k ⟶ Y), (L.map φ).toLie ≠ 0) : ¬HasTerminal C := fun _ =>
  (no_cocone L F e h).false
    { pt := ⊤_ C
      ι := { app := fun _ => terminal.from _, naturality := fun _ _ _ => terminal.hom_ext _ _ } }

/-- **Proposition 5.1**, first sentence, and **Remark 2.1**, for nonconstant maps of pairs, as the
morphisms of `ℋ` in Section 2.2 are. If the arrows of `C` give maps of pairs, and those out of the
spaces of the ladder are not constant, then the ladder has no cocone and no colimit, and `C` has no
terminal object. -/
theorem no_cocone_of_not_isConst {C : Type*} [Category C] (L : C ⥤ SymPair) (F : ℕ ⥤ C)
    (e : F ⋙ L ≅ ladder)
    (h : ∀ (k : ℕ) (Y : C) (φ : F.obj k ⟶ Y), ¬SymPair.IsConst (L.map φ)) :
    IsEmpty (Cocone F) ∧ ¬HasColimit F ∧ ¬HasTerminal C :=
  have h' k Y φ h0 := h k Y φ (SymPair.isConst_of_eq_zero h0)
  ⟨no_cocone L F e h', no_colimit L F e h', no_terminal L F e h'⟩

/-! ### A category for the proposition -/

/-- The homomorphisms of pairs for which the map `X → Y` of symmetric spaces is an immersion: an
element of `𝔤_X` that is mapped into `𝔨_Y` lies in `𝔨_X`, so `𝔤_X/𝔨_X → 𝔤_Y/𝔨_Y` is injective. All
maps of type (a) of Section 2.2, the totally geodesic isometric embeddings, are of this kind, in
particular the families M1 and M2 (see `Fields.lean`). -/
def immersion : MorphismProperty SymPair := fun X Y f =>
  ∀ x, Y.θ (f.toLie x) = f.toLie x → X.θ x = x

instance : immersion.IsMultiplicative where
  id_mem _ _ h := h
  comp_mem f _ hf hg x h := hf x (hg (f.toLie x) h)

/-- An injective homomorphism that commutes with the involutions is an immersion. -/
theorem immersion_of_injective {X Y : SymPair} (f : X ⟶ Y) (hf : Function.Injective f.toLie)
    (h : ∀ x, f.toLie (X.θ x) = Y.θ (f.toLie x)) : immersion f :=
  fun x hx => hf ((h x).trans hx)

/-- The category of symmetric pairs and immersions, a version of `ℋ` on the level of Lie algebras.
The morphisms of `ℋ`, those of type (a) of Section 2.2, give arrows of it. -/
abbrev Emb := WideSubcategory immersion

/-- `ℍⁿ_ℝ` as an object of `Emb`. -/
def hypE (n : ℕ) : Emb := ⟨hyp n⟩

/-- The ladder map M1 as an arrow of `Emb`. -/
def ladderMapE (n : ℕ) : hypE n ⟶ hypE (n + 1) :=
  ⟨ladderMap n, immersion_of_injective _ (embed_injective _ (incl_transpose_mul n)) (up_cartan n)⟩

/-- The ladder `ℍ² → ℍ³ → …` in `Emb`. -/
def ladderE : ℕ ⥤ Emb := Functor.ofSequence fun k => ladderMapE (k + 2)

theorem ladderE_map_succ (k : ℕ) :
    ladderE.map (homOfLE (Nat.le_add_right k 1)) = ladderMapE (k + 2) :=
  Functor.ofSequence_map_homOfLE_succ _ k

/-- The ladder in `Emb` lies over the ladder of symmetric pairs. -/
def ladderEIso : ladderE ⋙ wideSubcategoryInclusion immersion ≅ ladder where
  hom := NatTrans.ofSequence (fun k => 𝟙 (hyp (k + 2))) (fun k => by
    rw [ladder_map_succ, Functor.comp_map, ladderE_map_succ]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  inv := NatTrans.ofSequence (fun k => 𝟙 (hyp (k + 2))) (fun k => by
    rw [ladder_map_succ, Functor.comp_map, ladderE_map_succ]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  hom_inv_id := by
    ext k : 2
    exact Category.comp_id _
  inv_hom_id := by
    ext k : 2
    exact Category.comp_id _

/-- An immersion of `ℍⁿ`, `n ≥ 1`, is not constant. -/
theorem immersion_not_isConst {n : ℕ} [NeZero n] {Y : SymPair} {f : hyp n ⟶ Y} (hf : immersion f) :
    ¬SymPair.IsConst f := by
  intro h
  have h1 : cartan (el (0 : so (Fin n) ℝ) (Pi.single 0 1)) = el 0 (Pi.single 0 1) := hf _ (h _)
  rw [cartan_el, el_inj] at h1
  have h2 := congrFun h1.2 0
  simp at h2
  linarith

/-- The arrows of `Emb` out of the ladder are not constant. -/
theorem ladderE_not_isConst (k : ℕ) (Y : Emb) (φ : ladderE.obj k ⟶ Y) :
    ¬SymPair.IsConst ((wideSubcategoryInclusion immersion).map φ) :=
  immersion_not_isConst (n := k + 2) φ.property

/-- **Proposition 5.1** for `Emb`: there is no cocone and no colimit. -/
theorem ladderE_no_colimit : IsEmpty (Cocone ladderE) ∧ ¬HasColimit ladderE :=
  have h := no_cocone_of_not_isConst _ _ ladderEIso ladderE_not_isConst
  ⟨h.1, h.2.1⟩

/-- **Remark 2.1** for `Emb`: there is no terminal object. -/
theorem emb_no_terminal : ¬HasTerminal Emb :=
  (no_cocone_of_not_isConst _ _ ladderEIso ladderE_not_isConst).2.2

/-! ### The ind-object -/

section Ind

universe u
variable {C : Type u} [Category.{0} C]

/-- The ind-object of a sequence in `C`: Mathlib's formal colimit of the sequence. -/
noncomputable def indObj (F : ℕ ⥤ C) : Ind C := (Ind.lim ℕ).obj F

/-- "In `Ind(ℋ)` the system is itself an object, and that object is its colimit." -/
noncomputable def indObjIsColimit (F : ℕ ⥤ C) :
    IsColimit (colimit.cocone (F ⋙ Ind.yoneda)) := colimit.isColimit _

theorem indObj_eq (F : ℕ ⥤ C) : indObj F = (colimit.cocone (F ⋙ Ind.yoneda)).pt := rfl

/-- The morphisms from the ind-object to an object `Y` of `C` are the cocones on the sequence with
vertex `Y`. This is "equivalently a morphism `ℍ^∞ → Y`" in Definition 5.2. -/
noncomputable def indHomEquiv (F : ℕ ⥤ C) (Y : C) :
    (indObj F ⟶ Ind.yoneda.obj Y) ≃ (F ⟶ (Functor.const ℕ).obj Y) :=
  (colimit.isColimit (F ⋙ Ind.yoneda)).homEquiv.trans
    { toFun := fun α =>
        { app := fun k => Ind.yoneda.preimage (α.app k)
          naturality := fun i j f => Ind.yoneda.map_injective (by
            simpa using α.naturality f) }
      invFun := fun β =>
        { app := fun k => Ind.yoneda.map (β.app k)
          naturality := fun i j f => by
            have := congrArg Ind.yoneda.map (β.naturality f)
            rw [Functor.map_comp, Functor.map_comp] at this
            exact this.trans (congrArg _ (Ind.yoneda.map_id Y)) }
      left_inv := fun α => by
        ext k : 2
        simp
      right_inv := fun β => by
        ext k : 2
        simp }

/-- The cocone that belongs to `φ : ℍ^∞ → Y` consists of the restrictions of `φ`. For `k = 0` this
is the "prescribed inner value" of Definition 5.2. -/
theorem indHomEquiv_app (F : ℕ ⥤ C) (Y : C) (φ : indObj F ⟶ Ind.yoneda.obj Y) (k : ℕ) :
    Ind.yoneda.map ((indHomEquiv F Y φ).app k) = colimit.ι (F ⋙ Ind.yoneda) k ≫ φ :=
  Ind.yoneda.map_preimage _

/-- The same for a target `Y` in `Ind(ℋ)`. -/
noncomputable def indHomEquiv' (F : ℕ ⥤ C) (Y : Ind C) :
    (indObj F ⟶ Y) ≃ (F ⋙ Ind.yoneda ⟶ (Functor.const ℕ).obj Y) :=
  (colimit.isColimit (F ⋙ Ind.yoneda)).homEquiv

/-- **Definition 5.2**, interior solution: the morphisms `ℍ^∞ → Y` that extend the inner value `β`
at the bottom of the ladder are the cocones with vertex `Y` and the first map `β`. -/
noncomputable def interiorEquiv (F : ℕ ⥤ C) (Y : Ind C)
    (β : (F ⋙ Ind.yoneda).obj 0 ⟶ Y) :
    {φ : indObj F ⟶ Y // colimit.ι (F ⋙ Ind.yoneda) 0 ≫ φ = β} ≃
      {c : F ⋙ Ind.yoneda ⟶ (Functor.const ℕ).obj Y // c.app 0 = β} :=
  (indHomEquiv' F Y).subtypeEquiv fun _ => Iff.rfl

/-- If a sequence has no cocone in `C`, there is no morphism from its ind-object to an object of
`C`. In particular the ind-object does not come from `C`. -/
theorem isEmpty_indHom {F : ℕ ⥤ C} (hF : IsEmpty (Cocone F)) (Y : C) :
    IsEmpty (indObj F ⟶ Ind.yoneda.obj Y) :=
  ⟨fun φ => hF.false ⟨Y, indHomEquiv F Y φ⟩⟩

end Ind

/-- The ind-object `ℍ^∞_ℝ`. -/
noncomputable def hypInfty : Ind Emb := indObj ladderE

/-- **Proposition 5.1**, "its colimit lives only in `Ind(ℋ)`", and Definition 5.2, "`Y` lies in
`Ind(ℋ)` and never in `ℋ`": no object of `Emb` receives a morphism from `ℍ^∞`, so none is isomorphic
to it. -/
theorem hypInfty_not_in_emb (Y : Emb) :
    IsEmpty (hypInfty ⟶ Ind.yoneda.obj Y) ∧ IsEmpty (hypInfty ≅ Ind.yoneda.obj Y) :=
  have h := isEmpty_indHom ladderE_no_colimit.1 Y
  ⟨h, ⟨fun i => h.false i.hom⟩⟩

/-! ### What the hypothesis excludes -/

/-- The zero pair, a point. -/
def pointPair : SymPair where
  alg := so (Fin 0) ℝ
  θ := LieEquiv.refl
  θ_θ := fun _ => rfl

instance (X : SymPair) : Unique (X ⟶ pointPair) where
  default := ⟨0, fun _ _ => rfl⟩
  uniq _ := SymPair.hom_ext fun _ => Subtype.ext (Matrix.ext fun i => i.elim0)

/-- The point is a terminal object of the category of all homomorphisms of pairs. -/
theorem symPair_hasTerminal : HasTerminal SymPair := hasTerminal_of_unique pointPair

/-- The cocone of constant maps from the ladder to a point. -/
def pointCocone : Cocone ladder where
  pt := pointPair
  ι := { app := fun k => (default : ladder.obj k ⟶ pointPair)
         naturality := fun i _ _ =>
          Subsingleton.elim (α := (ladder.obj i ⟶ pointPair)) _ _ }

/-- In the category of all homomorphisms of pairs the ladder has a colimit, the point. So
Proposition 5.1 and Remark 2.1 need that the morphisms are not constant, which holds for the
embeddings of Section 2.2. -/
def ladderColimitPoint : IsColimit pointCocone where
  desc c := ⟨0, fun _ _ => map_zero c.pt.θ⟩
  fac c k := SymPair.hom_ext fun x => by
    rw [cocone_eq_zero c k]
    rfl
  uniq c f _ := SymPair.hom_ext fun x => by
    have h : x = 0 := Subtype.ext (Matrix.ext fun i => i.elim0)
    rw [h, map_zero, map_zero]

/-- The conjugation by a diagonal matrix of signs on `𝔰𝔬(k)`. -/
def conjSign {k : Type*} [Fintype k] [DecidableEq k] (ε : k → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    so k ℝ ≃ₗ⁅ℝ⁆ so k ℝ :=
  have h1 : diagonal ε * diagonal ε = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hε)
  have h2 (M : Matrix k k ℝ) : diagonal ε * (diagonal ε * M) = M := by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h3 (A : so k ℝ) : conjSo (diagonal ε) (conjSo (diagonal ε) A) = A := Subtype.ext (by
    change diagonal ε * (diagonal ε * A.1 * (diagonal ε)ᵀ) * (diagonal ε)ᵀ = A.1
    simp only [diagonal_transpose, Matrix.mul_assoc, h1, h2, Matrix.mul_one])
  { toFun := conjSo (diagonal ε)
    invFun := conjSo (diagonal ε)
    left_inv := h3
    right_inv := h3
    map_add' := fun A B => Subtype.ext (by
      change diagonal ε * (A.1 + B.1) * (diagonal ε)ᵀ = _ * _ * _ + _ * _ * _
      rw [Matrix.mul_add, Matrix.add_mul])
    map_smul' := fun c A => Subtype.ext (by
      change diagonal ε * (c • A.1) * (diagonal ε)ᵀ = c • (_ * _ * _)
      rw [Matrix.mul_smul, Matrix.smul_mul])
    map_lie' := fun {A B} => Subtype.ext (by
      change diagonal ε * (A.1 * B.1 - B.1 * A.1) * (diagonal ε)ᵀ =
        diagonal ε * A.1 * (diagonal ε)ᵀ * (diagonal ε * B.1 * (diagonal ε)ᵀ) -
          diagonal ε * B.1 * (diagonal ε)ᵀ * (diagonal ε * A.1 * (diagonal ε)ᵀ)
      simp only [diagonal_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2]) }

/-- The compact dual `S^n = SO(n+1)/SO(n)` as a symmetric pair: `𝔰𝔬(n+1)` with the conjugation by
`diag(-1, …, -1, 1)`. -/
def sphere (n : ℕ) : SymPair where
  alg := so (Fin n ⊕ Fin 1) ℝ
  θ := conjSign (Sum.elim (fun _ => -1) fun _ => 1) (by rintro (_ | _) <;> simp)
  θ_θ := (conjSign _ _).left_inv

/-- The family M3 does not consist of nonconstant maps of pairs. For `n ≥ 2` the only homomorphism
of pairs from `ℍⁿ` to `S^N` is zero. -/
theorem hom_to_sphere_eq_zero {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (f : hyp n ⟶ sphere N) :
    f.toLie = 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact eq_zero_of_compact (m := Fin n) f.toLie

/-- The family M7 links every `ℍⁿ` with the one group `Mp₂(ℝ)`, whose Lie algebra is `𝔰𝔩₂(ℝ)`. For
`n ≥ 3` every homomorphism `𝔰𝔬(n,1) → 𝔰𝔩₂(ℝ)` is zero, so these links are not maps of pairs. -/
theorem eq_zero_of_sl2 {n : ℕ} (hn : 3 ≤ n)
    (f : so1 n →ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) : f = 0 := by
  refine eq_zero_of_finrank_lt (by omega) ?_ f
  have h1 : finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ≤ 4 :=
    (Submodule.finrank_le _).trans (by simp [finrank_matrix])
  have h2 : 6 ≤ n * (n + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]
    nlinarith
  omega

end AtlasMapping
