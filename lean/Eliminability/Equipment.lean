/-
"On the Eliminability of Isomorphic Intermediate Representations in Polyglot Runtime Boundaries",
Remark 7.4, for the double category `𝒫` itself.

The remark cites Shulman's theorem that a fibrant double category is equivalent to a proarrow
equipment, and concludes that the bicategorical and the double-categorical formulations of a
fibrant `𝒫` are interchangeable. The general theorem is not proved here. For `𝒫` the file proves
what it says:
  * the compile-class arrows with the squares between identity host-class arrows are a bicategory
    `P.Hor`, and the host-class arrows with the squares between identity compile-class arrows are a
    bicategory `P.Ver` (Mathlib's `Bicategory`);
  * if every host-class arrow has a companion, `v ↦ v_*` is a pseudofunctor `P.Ver ⥤ᵖ P.Hor`, the
    identity on objects and bijective on 2-cells;
  * `𝒫` is fibrant exactly when every host-class arrow is represented by a compile-class arrow that
    has a right adjoint in `P.Hor`; so for a fibrant `𝒫` the pseudofunctor is a proarrow equipment;
  * the squares of `𝒫` are 2-cells of `P.Hor`: a square with sides `f, f', v, v'` is a 2-cell from
    `v'_* ∘ f` to `f' ∘ v_*`. So the equipment determines the double category.
There is at most one 2-cell between two arrows, so all coherence laws hold.
-/
import Eliminability.DoubleCategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

namespace Eliminability

open CategoryTheory Bicategory

universe v v₁ v₂ u

/-! ### Bicategories with at most one 2-cell between two arrows -/

/-- Data for a bicategory in which there is at most one 2-cell between two arrows. The coherence
laws hold because the two sides are 2-cells with the same boundary. -/
@[implicit_reducible]
def thinBicategory {B : Type u} [CategoryStruct.{v} B] (cat : ∀ a b : B, Category.{0} (a ⟶ b))
    (sub : ∀ {a b : B} (f g : a ⟶ b), Subsingleton (f ⟶ g))
    (wl : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}, (g ⟶ h) → (f ≫ g ⟶ f ≫ h))
    (wr : ∀ {a b c : B} {f g : a ⟶ b}, (f ⟶ g) → ∀ h : b ⟶ c, f ≫ h ⟶ g ≫ h)
    (as : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d), (f ≫ g) ≫ h ≅ f ≫ g ≫ h)
    (lu : ∀ {a b : B} (f : a ⟶ b), 𝟙 a ≫ f ≅ f) (ru : ∀ {a b : B} (f : a ⟶ b), f ≫ 𝟙 b ≅ f) :
    Bicategory.{0, v} B where
  homCategory := cat
  whiskerLeft f _ _ η := wl f η
  whiskerRight η h := wr η h
  associator := as
  leftUnitor := lu
  rightUnitor := ru
  whiskerLeft_id _ _ := (sub _ _).elim _ _
  whiskerLeft_comp _ _ _ _ _ _ := (sub _ _).elim _ _
  id_whiskerLeft _ := (sub _ _).elim _ _
  comp_whiskerLeft _ _ _ _ _ := (sub _ _).elim _ _
  id_whiskerRight _ _ := (sub _ _).elim _ _
  comp_whiskerRight _ _ _ := (sub _ _).elim _ _
  whiskerRight_id _ := (sub _ _).elim _ _
  whiskerRight_comp _ _ _ := (sub _ _).elim _ _
  whisker_assoc _ _ _ _ _ := (sub _ _).elim _ _
  whisker_exchange _ _ := (sub _ _).elim _ _
  pentagon _ _ _ _ := (sub _ _).elim _ _
  triangle _ _ := (sub _ _).elim _ _

variable {Env : Type u} (P : Runtimes.{v₁, v₂} Env)

/-! ### Squares with identity sides -/

/-- A square between identity host-class arrows says that the payload maps of its two compile-class
sides agree. -/
theorem Runtimes.nonempty_hCell_iff {A B : Env} (f g : P.compile.Hom A B) :
    Nonempty (P.double.Sq f g (P.host.id A) (P.host.id B)) ↔ P.payC f = P.payC g := by
  rw [P.nonempty_sq_iff, P.payH_id, P.payH_id, Category.comp_id, Category.id_comp]

/-- A square between identity compile-class arrows says that the payload maps of its two host-class
sides agree. -/
theorem Runtimes.nonempty_vCell_iff {A B : Env} (v w : P.host.Hom A B) :
    Nonempty (P.double.Sq (P.compile.id A) (P.compile.id B) v w) ↔ P.payH v = P.payH w := by
  rw [P.nonempty_sq_iff, P.payC_id, P.payC_id, Category.comp_id, Category.id_comp]
  exact eq_comm

/-- The square between identity host-class arrows for two compile-class arrows with one payload
map. -/
def Runtimes.hCell {A B : Env} {f g : P.compile.Hom A B} (h : P.payC f = P.payC g) :
    P.double.Sq f g (P.host.id A) (P.host.id B) :=
  ⟨by rw [P.payH_id, P.payH_id, h, Category.comp_id, Category.id_comp]⟩

/-- The square between identity compile-class arrows for two host-class arrows with one payload
map. -/
def Runtimes.vCell {A B : Env} {v w : P.host.Hom A B} (h : P.payH v = P.payH w) :
    P.double.Sq (P.compile.id A) (P.compile.id B) v w :=
  ⟨by rw [P.payC_id, P.payC_id, h, Category.comp_id, Category.id_comp]⟩

variable {P} in
lemma Runtimes.payC_of_hCell {A B : Env} {f g : P.compile.Hom A B}
    (α : P.double.Sq f g (P.host.id A) (P.host.id B)) : P.payC f = P.payC g :=
  (P.nonempty_hCell_iff f g).1 ⟨α⟩

variable {P} in
lemma Runtimes.payH_of_vCell {A B : Env} {v w : P.host.Hom A B}
    (α : P.double.Sq (P.compile.id A) (P.compile.id B) v w) : P.payH v = P.payH w :=
  (P.nonempty_vCell_iff v w).1 ⟨α⟩

/-! ### The two bicategories -/

/-- The runtime environments with the compile-class arrows as 1-cells and the squares of `𝒫` between
identity host-class arrows as 2-cells. -/
structure Runtimes.Hor (P : Runtimes.{v₁, v₂} Env) where
  /-- the runtime environment -/
  env : Env

instance : CategoryStruct.{v₁} P.Hor where
  Hom A B := P.compile.Hom A.env B.env
  id A := P.compile.id A.env
  comp f g := P.compile.comp f g

/-- The payload map of a 1-cell of `P.Hor`. -/
def Runtimes.horPay {A B : P.Hor} (f : A ⟶ B) : P.contents A.env ⟶ P.contents B.env := P.payC f

lemma Runtimes.horPay_id (A : P.Hor) : P.horPay (𝟙 A) = 𝟙 _ := P.payC_id _

lemma Runtimes.horPay_comp {A B C : P.Hor} (f : A ⟶ B) (g : B ⟶ C) :
    P.horPay (f ≫ g) = P.horPay f ≫ P.horPay g := P.payC_comp _ _

/-- The 2-cells of `P.Hor` and their composition. -/
instance Runtimes.horCat (A B : P.Hor) : Category.{0} (A ⟶ B) where
  Hom f g := P.double.Sq f g (P.host.id A.env) (P.host.id B.env)
  id f := P.double.vId f
  comp α β := P.hCell ((payC_of_hCell α).trans (payC_of_hCell β))
  id_comp _ := (P.subsingleton_sq _ _ _ _).elim _ _
  comp_id _ := (P.subsingleton_sq _ _ _ _).elim _ _
  assoc _ _ _ := (P.subsingleton_sq _ _ _ _).elim _ _

instance Runtimes.subsingleton_hor {A B : P.Hor} (f g : A ⟶ B) : Subsingleton (f ⟶ g) :=
  P.subsingleton_sq _ _ _ _

/-- The 2-cell of `P.Hor` for two arrows with one payload map. -/
def Runtimes.horCell {A B : P.Hor} {f g : A ⟶ B} (h : P.horPay f = P.horPay g) : f ⟶ g :=
  P.hCell h

variable {P} in
lemma Runtimes.horPay_of_cell {A B : P.Hor} {f g : A ⟶ B} (α : f ⟶ g) : P.horPay f = P.horPay g :=
  payC_of_hCell α

/-- The invertible 2-cell of `P.Hor` for two arrows with one payload map. -/
def Runtimes.horIso {A B : P.Hor} {f g : A ⟶ B} (h : P.horPay f = P.horPay g) : f ≅ g where
  hom := P.horCell h
  inv := P.horCell h.symm
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- The horizontal bicategory of `𝒫`. -/
instance Runtimes.horBicategory : Bicategory.{0, v₁} P.Hor :=
  thinBicategory P.horCat P.subsingleton_hor
    (fun f _ _ α => P.horCell (by rw [P.horPay_comp, P.horPay_comp, horPay_of_cell α]))
    (fun α h => P.horCell (by rw [P.horPay_comp, P.horPay_comp, horPay_of_cell α]))
    (fun _ _ _ => P.horIso (by simp only [P.horPay_comp, Category.assoc]))
    (fun _ => P.horIso (by rw [P.horPay_comp, P.horPay_id, Category.id_comp]))
    (fun _ => P.horIso (by rw [P.horPay_comp, P.horPay_id, Category.comp_id]))

/-- The runtime environments with the host-class arrows as 1-cells and the squares of `𝒫` between
identity compile-class arrows as 2-cells. -/
structure Runtimes.Ver (P : Runtimes.{v₁, v₂} Env) where
  /-- the runtime environment -/
  env : Env

instance : CategoryStruct.{v₂} P.Ver where
  Hom A B := P.host.Hom A.env B.env
  id A := P.host.id A.env
  comp f g := P.host.comp f g

/-- The payload map of a 1-cell of `P.Ver`. -/
def Runtimes.verPay {A B : P.Ver} (f : A ⟶ B) : P.contents A.env ⟶ P.contents B.env := P.payH f

lemma Runtimes.verPay_id (A : P.Ver) : P.verPay (𝟙 A) = 𝟙 _ := P.payH_id _

lemma Runtimes.verPay_comp {A B C : P.Ver} (f : A ⟶ B) (g : B ⟶ C) :
    P.verPay (f ≫ g) = P.verPay f ≫ P.verPay g := P.payH_comp _ _

/-- The 2-cells of `P.Ver` and their composition. -/
instance Runtimes.verCat (A B : P.Ver) : Category.{0} (A ⟶ B) where
  Hom f g := P.double.Sq (P.compile.id A.env) (P.compile.id B.env) f g
  id f := P.double.hId f
  comp α β := P.vCell ((payH_of_vCell α).trans (payH_of_vCell β))
  id_comp _ := (P.subsingleton_sq _ _ _ _).elim _ _
  comp_id _ := (P.subsingleton_sq _ _ _ _).elim _ _
  assoc _ _ _ := (P.subsingleton_sq _ _ _ _).elim _ _

instance Runtimes.subsingleton_ver {A B : P.Ver} (f g : A ⟶ B) : Subsingleton (f ⟶ g) :=
  P.subsingleton_sq _ _ _ _

/-- The 2-cell of `P.Ver` for two arrows with one payload map. -/
def Runtimes.verCell {A B : P.Ver} {f g : A ⟶ B} (h : P.verPay f = P.verPay g) : f ⟶ g :=
  P.vCell h

variable {P} in
lemma Runtimes.verPay_of_cell {A B : P.Ver} {f g : A ⟶ B} (α : f ⟶ g) : P.verPay f = P.verPay g :=
  payH_of_vCell α

/-- The invertible 2-cell of `P.Ver` for two arrows with one payload map. -/
def Runtimes.verIso {A B : P.Ver} {f g : A ⟶ B} (h : P.verPay f = P.verPay g) : f ≅ g where
  hom := P.verCell h
  inv := P.verCell h.symm
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- The vertical bicategory of `𝒫`. -/
instance Runtimes.verBicategory : Bicategory.{0, v₂} P.Ver :=
  thinBicategory P.verCat P.subsingleton_ver
    (fun f _ _ α => P.verCell (by rw [P.verPay_comp, P.verPay_comp, verPay_of_cell α]))
    (fun α h => P.verCell (by rw [P.verPay_comp, P.verPay_comp, verPay_of_cell α]))
    (fun _ _ _ => P.verIso (by simp only [P.verPay_comp, Category.assoc]))
    (fun _ => P.verIso (by rw [P.verPay_comp, P.verPay_id, Category.id_comp]))
    (fun _ => P.verIso (by rw [P.verPay_comp, P.verPay_id, Category.comp_id]))

/-! ### The companions as a pseudofunctor -/

/-- The companion of a host-class arrow has the payload map of the arrow. -/
theorem Runtimes.payC_companion {A C : Env} {v : P.host.Hom A C} (c : P.double.Companion v) :
    P.payC c.f = P.payH v := by
  have : P.payC c.f ≫ P.payH (P.host.id C) = P.payH v ≫ P.payC (P.compile.id C) := c.α.down
  rwa [P.payH_id, P.payC_id, Category.comp_id, Category.comp_id] at this

/-- The companion of a host-class arrow as a 1-cell of `P.Hor`. -/
def Runtimes.compArrow (c : ∀ {A C : Env} (v : P.host.Hom A C), P.double.Companion v)
    {A C : P.Ver} (v : A ⟶ C) : (⟨A.env⟩ : P.Hor) ⟶ ⟨C.env⟩ := (c v).f

lemma Runtimes.horPay_compArrow
    (c : ∀ {A C : Env} (v : P.host.Hom A C), P.double.Companion v) {A C : P.Ver} (v : A ⟶ C) :
    P.horPay (P.compArrow c v) = P.verPay v := P.payC_companion (c v)

/-- **Remark 7.4, the pseudofunctor.** If every host-class arrow `v` has a companion `v_*`, then
`v ↦ v_*` is a pseudofunctor from the host-class arrows to the compile-class arrows, the identity on
objects. -/
def Runtimes.companionFunctor
    (c : ∀ {A C : Env} (v : P.host.Hom A C), P.double.Companion v) : P.Ver ⥤ᵖ P.Hor where
  obj A := ⟨A.env⟩
  map v := P.compArrow c v
  map₂ {_ _ v w} α := P.horCell
    (((P.horPay_compArrow c v).trans (verPay_of_cell α)).trans (P.horPay_compArrow c w).symm)
  map₂_id _ := P.subsingleton_hor _ _ |>.elim _ _
  map₂_comp _ _ := P.subsingleton_hor _ _ |>.elim _ _
  mapId A := P.horIso (f := P.compArrow c (𝟙 A)) (g := 𝟙 _)
    (by rw [P.horPay_compArrow, P.verPay_id, P.horPay_id])
  mapComp v w := P.horIso (f := P.compArrow c (v ≫ w)) (g := P.compArrow c v ≫ P.compArrow c w)
    (by rw [P.horPay_compArrow, P.verPay_comp, P.horPay_comp, P.horPay_compArrow,
      P.horPay_compArrow])
  map₂_whisker_left _ _ _ _ := P.subsingleton_hor _ _ |>.elim _ _
  map₂_whisker_right _ _ := P.subsingleton_hor _ _ |>.elim _ _
  map₂_associator _ _ _ := P.subsingleton_hor _ _ |>.elim _ _
  map₂_left_unitor _ := P.subsingleton_hor _ _ |>.elim _ _
  map₂_right_unitor _ := P.subsingleton_hor _ _ |>.elim _ _

/-- The pseudofunctor is bijective on 2-cells ("locally fully faithful"). -/
theorem Runtimes.companionFunctor_map₂_bijective
    (c : ∀ {A C : Env} (v : P.host.Hom A C), P.double.Companion v) {A C : P.Ver} (v w : A ⟶ C) :
    Function.Bijective fun α : v ⟶ w => (P.companionFunctor c).map₂ α := by
  refine ⟨fun α β _ => (P.subsingleton_ver _ _).elim _ _,
    fun β => ⟨?_, (P.subsingleton_hor _ _).elim _ _⟩⟩
  have h : P.horPay (P.compArrow c v) = P.horPay (P.compArrow c w) := horPay_of_cell β
  rw [P.horPay_compArrow, P.horPay_compArrow] at h
  exact P.verCell h

/-! ### Adjoints and fibrancy -/

/-- A compile-class arrow has a right adjoint in `P.Hor` exactly when some compile-class arrow in
the other direction has the inverse payload map. -/
theorem Runtimes.isLeftAdjoint_iff {A C : P.Hor} (f : A ⟶ C) :
    IsLeftAdjoint f ↔ ∃ g : C ⟶ A, P.horPay f ≫ P.horPay g = 𝟙 _ ∧
      P.horPay g ≫ P.horPay f = 𝟙 _ := by
  constructor
  · rintro ⟨⟨g, adj⟩⟩
    have h1 := horPay_of_cell adj.unit
    have h2 := horPay_of_cell adj.counit
    rw [P.horPay_id, P.horPay_comp] at h1 h2
    exact ⟨g, h1.symm, h2⟩
  · rintro ⟨g, h1, h2⟩
    exact ⟨⟨g,
      { unit := P.horCell (by rw [P.horPay_id, P.horPay_comp, h1])
        counit := P.horCell (by rw [P.horPay_id, P.horPay_comp, h2])
        left_triangle := (P.subsingleton_hor _ _).elim _ _
        right_triangle := (P.subsingleton_hor _ _).elim _ _ }⟩⟩

/-- **Remark 7.4, fibrancy in the language of the bicategory.** `𝒫` is fibrant exactly when every
host-class arrow `v` has the payload map of a compile-class arrow that has a right adjoint in the
bicategory `P.Hor`. -/
theorem Runtimes.fibrant_iff_leftAdjoint : P.double.Fibrant ↔ ∀ {A C : Env} (v : P.host.Hom A C),
    ∃ f : (⟨A⟩ : P.Hor) ⟶ ⟨C⟩, P.horPay f = P.payH v ∧ IsLeftAdjoint f := by
  rw [P.fibrant_iff_companion_conjoint]
  constructor
  · intro h A C v
    obtain ⟨f, hf⟩ := (P.nonempty_companion_iff v).1 (h v).1
    obtain ⟨g, h1, h2⟩ := (P.nonempty_conjoint_iff_inverse v).1 (h v).2
    refine ⟨f, hf, (P.isLeftAdjoint_iff _).2 ⟨g, ?_, ?_⟩⟩
    · exact (congrArg (· ≫ P.payC g) hf).trans h2
    · exact (congrArg (P.payC g ≫ ·) hf).trans h1
  · intro h A C v
    obtain ⟨f, hf, hadj⟩ := h v
    obtain ⟨g, h1, h2⟩ := (P.isLeftAdjoint_iff f).1 hadj
    refine ⟨(P.nonempty_companion_iff v).2 ⟨f, hf⟩,
      (P.nonempty_conjoint_iff_inverse v).2 ⟨g, ?_, ?_⟩⟩
    · exact (congrArg (P.horPay g ≫ ·) hf).symm.trans h2
    · exact (congrArg (· ≫ P.horPay g) hf).symm.trans h1

/-- **Remark 7.4, the equipment of a fibrant `𝒫`.** The companions of the host-class arrows have
right adjoints in `P.Hor`, namely the conjoints. With `companionFunctor` and
`companionFunctor_map₂_bijective` this makes `v ↦ v_*` a proarrow equipment. -/
theorem Runtimes.isLeftAdjoint_companion (h : P.double.Fibrant)
    (c : ∀ {A C : Env} (v : P.host.Hom A C), P.double.Companion v) {A C : P.Ver} (v : A ⟶ C) :
    IsLeftAdjoint ((P.companionFunctor c).map v) := by
  obtain ⟨g, h1, h2⟩ := (P.nonempty_conjoint_iff_inverse v).1
    ((P.fibrant_iff_companion_conjoint.1 h) v).2
  have hf := P.payC_companion (c v)
  exact (P.isLeftAdjoint_iff (P.compArrow c v)).2 ⟨g,
    (congrArg (· ≫ P.payC g) hf).trans h2, (congrArg (P.payC g ≫ ·) hf).trans h1⟩

/-! ### The squares as 2-cells -/

/-- **Remark 7.4, the squares.** Let `v_*` and `v'_*` be companions of `v` and `v'`. There is a
square of `𝒫` with sides `f, f', v, v'` exactly when there is a square with identity host-class
sides from the composite of `f` and `v'_*` to the composite of `v_*` and `f'`. -/
theorem Runtimes.nonempty_sq_iff_hCell {A B C D : Env} {v : P.host.Hom A C} {v' : P.host.Hom B D}
    (c : P.double.Companion v) (c' : P.double.Companion v') (f : P.compile.Hom A B)
    (f' : P.compile.Hom C D) :
    Nonempty (P.double.Sq f f' v v') ↔ Nonempty (P.double.Sq (P.compile.comp f c'.f)
      (P.compile.comp c.f f') (P.host.id A) (P.host.id D)) := by
  have e1 : P.payC (P.compile.comp f c'.f) = P.payC f ≫ P.payH v' :=
    (P.payC_comp _ _).trans (congrArg (P.payC f ≫ ·) (P.payC_companion c'))
  have e2 : P.payC (P.compile.comp c.f f') = P.payH v ≫ P.payC f' :=
    (P.payC_comp _ _).trans (congrArg (· ≫ P.payC f') (P.payC_companion c))
  rw [P.nonempty_sq_iff, P.nonempty_hCell_iff]
  exact ⟨fun h => e1.trans (h.trans e2.symm), fun h => e1.symm.trans (h.trans e2)⟩

/-- The same with the conjoint `v^*` of the left side: a square with sides `f, f', v, v'` is a
2-cell from the composite of `v^*`, `f` and `v'_*` to `f'`. -/
theorem Runtimes.nonempty_sq_iff_conjoint {A B C D : Env} {v : P.host.Hom A C}
    {v' : P.host.Hom B D} (c : P.double.Conjoint v) (c' : P.double.Companion v')
    (f : P.compile.Hom A B) (f' : P.compile.Hom C D) :
    Nonempty (P.double.Sq f f' v v') ↔ Nonempty (P.double.Sq
      (P.compile.comp c.g (P.compile.comp f c'.f)) f' (P.host.id C) (P.host.id D)) := by
  have h1 : P.payC c.g ≫ P.payH v = P.payH (P.host.id C) ≫ P.payC (P.compile.id C) := c.α.down
  have h2 : P.payC (P.compile.id A) ≫ P.payH (P.host.id A) = P.payH v ≫ P.payC c.g := c.β.down
  rw [P.payH_id, P.payC_id, Category.comp_id] at h1 h2
  have e1 : P.payC (P.compile.comp c.g (P.compile.comp f c'.f)) =
      P.payC c.g ≫ P.payC f ≫ P.payH v' :=
    (P.payC_comp _ _).trans (congrArg (P.payC c.g ≫ ·)
      ((P.payC_comp _ _).trans (congrArg (P.payC f ≫ ·) (P.payC_companion c'))))
  rw [P.nonempty_sq_iff, P.nonempty_hCell_iff]
  constructor
  · intro h
    refine e1.trans ?_
    rw [h, ← Category.assoc, h1, Category.id_comp]
  · intro h
    rw [← e1.symm.trans h, ← Category.assoc, ← h2, Category.id_comp]

/-- **Remark 7.4, "interchangeable".** For a fibrant `𝒫` the double category and the equipment
determine each other: there is a pseudofunctor from the host-class to the compile-class arrows,
given by companions, that is the identity on objects and bijective on 2-cells, whose values have
right adjoints, and the squares of `𝒫` with sides `f, f', v, v'` are the 2-cells from `f ≫ v'_*` to
`v_* ≫ f'`. -/
theorem Runtimes.exists_equipment (h : P.double.Fibrant) :
    ∃ c : ∀ {A C : Env} (v : P.host.Hom A C), P.double.Companion v,
      (∀ {A C : P.Ver} (v w : A ⟶ C),
        Function.Bijective fun α : v ⟶ w => (P.companionFunctor c).map₂ α) ∧
      (∀ {A C : P.Ver} (v : A ⟶ C), IsLeftAdjoint ((P.companionFunctor c).map v)) ∧
      ∀ {A B C D : Env} (f : P.compile.Hom A B) (f' : P.compile.Hom C D) (v : P.host.Hom A C)
        (v' : P.host.Hom B D), Nonempty (P.double.Sq f f' v v') ↔
          Nonempty (P.double.Sq (P.compile.comp f (c v').f) (P.compile.comp (c v).f f')
            (P.host.id A) (P.host.id D)) := by
  refine ⟨fun v => (P.fibrant_iff_companion_conjoint.1 h v).1.some, ?_, ?_, ?_⟩
  · exact fun v w => P.companionFunctor_map₂_bijective _ v w
  · exact fun v => P.isLeftAdjoint_companion h _ v
  · exact fun f f' v v' => P.nonempty_sq_iff_hCell _ _ f f'

end Eliminability
