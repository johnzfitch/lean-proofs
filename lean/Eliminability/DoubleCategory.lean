/-
"On the Eliminability of Isomorphic Intermediate Representations in Polyglot Runtime Boundaries",
Section 7: strict double categories, companions, conjoints and cartesian squares, the polyglot
runtime double category `𝒫` (Definition 7.3), and its strictness and fibrancy (Proposition 7.8).

Mathlib has no double categories, so the general notions are defined here, for every strict double
category, and then applied to `𝒫`. The paper gets part (c) of Proposition 7.8 from Shulman's
theorem that a double category is fibrant exactly when every vertical arrow has a companion and a
conjoint. Here fibrancy is defined by cartesian fillers of niches, and part (c) is proved directly
for `𝒫`.

The horizontal and the vertical arrows are two categories on the same type of objects, so they are
kept as structure fields and not as instances.
-/
import Eliminability.Basic

namespace Eliminability

open CategoryTheory

universe w v₁ v₂ u

/-! ### Strict double categories -/

/-- A strict double category in the sense of Ehresmann, written out: objects, two categories of
arrows on them, and squares

    A --f--> B
    |u       |v
    C --g--> D

with identities and compositions in both directions. Composition is associative and unital in both
directions, the interchange law holds, and identities are compatible with composition. The laws
between squares are heterogeneous equalities where the sides agree by a law for arrows only. -/
structure StrictDouble (Obj : Type u) where
  /-- horizontal arrows -/
  H : Category.{v₁} Obj
  /-- vertical arrows -/
  V : Category.{v₂} Obj
  /-- squares with given top, bottom, left and right sides -/
  Sq : ∀ {A B C D : Obj}, H.Hom A B → H.Hom C D → V.Hom A C → V.Hom B D → Type w
  /-- the identity square on a vertical arrow -/
  hId : ∀ {A C : Obj} (v : V.Hom A C), Sq (H.id A) (H.id C) v v
  /-- the identity square on a horizontal arrow -/
  vId : ∀ {A B : Obj} (f : H.Hom A B), Sq f f (V.id A) (V.id B)
  /-- horizontal composition of squares -/
  hComp : ∀ {A B E C D F : Obj} {f : H.Hom A B} {g : H.Hom B E} {f' : H.Hom C D} {g' : H.Hom D F}
    {u : V.Hom A C} {v : V.Hom B D} {w : V.Hom E F},
    Sq f f' u v → Sq g g' v w → Sq (H.comp f g) (H.comp f' g') u w
  /-- vertical composition of squares -/
  vComp : ∀ {A B C D E F : Obj} {f : H.Hom A B} {g : H.Hom C D} {h : H.Hom E F}
    {u : V.Hom A C} {v : V.Hom B D} {u' : V.Hom C E} {v' : V.Hom D F},
    Sq f g u v → Sq g h u' v' → Sq f h (V.comp u u') (V.comp v v')
  hComp_assoc : ∀ {A B C D A' B' C' D' : Obj} {f : H.Hom A B} {g : H.Hom B C} {h : H.Hom C D}
    {f' : H.Hom A' B'} {g' : H.Hom B' C'} {h' : H.Hom C' D'} {u : V.Hom A A'} {v : V.Hom B B'}
    {w : V.Hom C C'} {x : V.Hom D D'} (α : Sq f f' u v) (β : Sq g g' v w) (γ : Sq h h' w x),
    HEq (hComp (hComp α β) γ) (hComp α (hComp β γ))
  hId_hComp : ∀ {A B C D : Obj} {f : H.Hom A B} {g : H.Hom C D} {u : V.Hom A C} {v : V.Hom B D}
    (α : Sq f g u v), HEq (hComp (hId u) α) α
  hComp_hId : ∀ {A B C D : Obj} {f : H.Hom A B} {g : H.Hom C D} {u : V.Hom A C} {v : V.Hom B D}
    (α : Sq f g u v), HEq (hComp α (hId v)) α
  vComp_assoc : ∀ {A B C D A' B' C' D' : Obj} {f : H.Hom A A'} {g : H.Hom B B'} {h : H.Hom C C'}
    {k : H.Hom D D'} {u : V.Hom A B} {v : V.Hom B C} {w : V.Hom C D} {u' : V.Hom A' B'}
    {v' : V.Hom B' C'} {w' : V.Hom C' D'} (α : Sq f g u u') (β : Sq g h v v') (γ : Sq h k w w'),
    HEq (vComp (vComp α β) γ) (vComp α (vComp β γ))
  vId_vComp : ∀ {A B C D : Obj} {f : H.Hom A B} {g : H.Hom C D} {u : V.Hom A C} {v : V.Hom B D}
    (α : Sq f g u v), HEq (vComp (vId f) α) α
  vComp_vId : ∀ {A B C D : Obj} {f : H.Hom A B} {g : H.Hom C D} {u : V.Hom A C} {v : V.Hom B D}
    (α : Sq f g u v), HEq (vComp α (vId g)) α
  interchange : ∀ {A B C A' B' C' A'' B'' C'' : Obj} {f : H.Hom A B} {g : H.Hom B C}
    {f' : H.Hom A' B'} {g' : H.Hom B' C'} {f'' : H.Hom A'' B''} {g'' : H.Hom B'' C''}
    {u : V.Hom A A'} {v : V.Hom B B'} {w : V.Hom C C'} {u' : V.Hom A' A''} {v' : V.Hom B' B''}
    {w' : V.Hom C' C''} (α : Sq f f' u v) (β : Sq g g' v w) (γ : Sq f' f'' u' v')
    (δ : Sq g' g'' v' w'),
    hComp (vComp α γ) (vComp β δ) = vComp (hComp α β) (hComp γ δ)
  hComp_vId : ∀ {A B C : Obj} (f : H.Hom A B) (g : H.Hom B C),
    hComp (vId f) (vId g) = vId (H.comp f g)
  vComp_hId : ∀ {A B C : Obj} (u : V.Hom A B) (v : V.Hom B C),
    vComp (hId u) (hId v) = hId (V.comp u v)
  hId_id : ∀ A : Obj, hId (V.id A) = vId (H.id A)

section StrictDouble

variable {Obj : Type u} (𝔻 : StrictDouble.{w, v₁, v₂} Obj)

/-- A companion of a vertical arrow `v : A → C`: a horizontal arrow `f : A ⇒ C` with squares on the
sides `f, id_C, v, id_C` and `id_A, f, id_A, v` (top, bottom, left, right), whose horizontal
composite is the identity square on `f` and whose vertical composite is the identity square on
`v`. -/
structure StrictDouble.Companion {A C : Obj} (v : 𝔻.V.Hom A C) where
  /-- the horizontal arrow -/
  f : 𝔻.H.Hom A C
  /-- the first square -/
  α : 𝔻.Sq f (𝔻.H.id C) v (𝔻.V.id C)
  /-- the second square -/
  β : 𝔻.Sq (𝔻.H.id A) f (𝔻.V.id A) v
  horizontal : HEq (𝔻.hComp β α) (𝔻.vId f)
  vertical : HEq (𝔻.vComp β α) (𝔻.hId v)

/-- A conjoint of a vertical arrow `v : A → C`: a horizontal arrow `g : C ⇒ A` with squares on the
sides `g, id_C, id_C, v` and `id_A, g, v, id_A`, whose horizontal composite is the identity square
on `g` and whose vertical composite is the identity square on `v`. -/
structure StrictDouble.Conjoint {A C : Obj} (v : 𝔻.V.Hom A C) where
  /-- the horizontal arrow -/
  g : 𝔻.H.Hom C A
  /-- the first square -/
  α : 𝔻.Sq g (𝔻.H.id C) (𝔻.V.id C) v
  /-- the second square -/
  β : 𝔻.Sq (𝔻.H.id A) g v (𝔻.V.id A)
  horizontal : HEq (𝔻.hComp α β) (𝔻.vId g)
  vertical : HEq (𝔻.vComp β α) (𝔻.hId v)

variable {𝔻} in
/-- A square with sides `N, M, f, g` is cartesian if every square with bottom `M` and sides
`h ≫ f` and `k ≫ g` factors through it, in exactly one way, by a square with sides `h` and `k`. -/
def StrictDouble.IsCartesian {A B C D : Obj} {N : 𝔻.H.Hom A B} {M : 𝔻.H.Hom C D} {f : 𝔻.V.Hom A C}
    {g : 𝔻.V.Hom B D} (α : 𝔻.Sq N M f g) : Prop :=
  ∀ {A' B' : Obj} (h : 𝔻.V.Hom A' A) (k : 𝔻.V.Hom B' B) (N' : 𝔻.H.Hom A' B')
    (β : 𝔻.Sq N' M (𝔻.V.comp h f) (𝔻.V.comp k g)), ∃! γ : 𝔻.Sq N' N h k, 𝔻.vComp γ α = β

/-- A double category is fibrant, in Shulman's terms a framed bicategory, if every niche
`f : A → C`, `M : C ⇒ D`, `g : B → D` has a cartesian filler. -/
def StrictDouble.Fibrant : Prop :=
  ∀ {A B C D : Obj} (f : 𝔻.V.Hom A C) (M : 𝔻.H.Hom C D) (g : 𝔻.V.Hom B D),
    ∃ (N : 𝔻.H.Hom A B) (α : 𝔻.Sq N M f g), IsCartesian α

end StrictDouble

/-! ### The polyglot runtime double category -/

/-- The data of Definition 7.3: runtime environments, compile-class arrows and host-class arrows,
each class with identities and closed under composition, and composable payload maps for both
classes. The two functors to `ByteSeq` agree on objects, so they share the map `contents`. -/
structure Runtimes (Env : Type u) where
  /-- compile-class arrows -/
  compile : Category.{v₁} Env
  /-- host-class arrows -/
  host : Category.{v₂} Env
  /-- the byte payloads that a runtime exchanges -/
  contents : Env → ByteSeq
  /-- the payload map of a compile-class arrow -/
  payC : ∀ {A B : Env}, compile.Hom A B → (contents A ⟶ contents B)
  /-- the payload map of a host-class arrow -/
  payH : ∀ {A B : Env}, host.Hom A B → (contents A ⟶ contents B)
  payC_id : ∀ A, payC (compile.id A) = 𝟙 _
  payC_comp : ∀ {A B C : Env} (f : compile.Hom A B) (g : compile.Hom B C),
    payC (compile.comp f g) = payC f ≫ payC g
  payH_id : ∀ A, payH (host.id A) = 𝟙 _
  payH_comp : ∀ {A B C : Env} (f : host.Hom A B) (g : host.Hom B C),
    payH (host.comp f g) = payH f ≫ payH g

section Runtimes

variable {Env : Type u} (P : Runtimes.{v₁, v₂} Env)

private lemma Runtimes.plift_heq {p q : Prop} (h : p = q) (a : PLift p) (b : PLift q) :
    HEq a b := by
  subst h; exact heq_of_eq (Subsingleton.elim _ _)

/-- Definition 7.3 and Proposition 7.8(a): the polyglot runtime double category `𝒫`, as a strict
double category. Horizontal arrows are compile-class, vertical arrows are host-class. There is one
square with sides `f, f', v, v'` if `U(v') ∘ U(f) = U(f') ∘ U(v)`, and none otherwise. -/
def Runtimes.double : StrictDouble.{0, v₁, v₂} Env where
  H := P.compile
  V := P.host
  Sq f f' v v' := PLift (P.payC f ≫ P.payH v' = P.payH v ≫ P.payC f')
  hId v := ⟨by rw [P.payC_id, P.payC_id, Category.id_comp, Category.comp_id]⟩
  vId f := ⟨by rw [P.payH_id, P.payH_id, Category.id_comp, Category.comp_id]⟩
  hComp α β := ⟨by
    rw [P.payC_comp, P.payC_comp, Category.assoc, β.down, ← Category.assoc, α.down,
      Category.assoc]⟩
  vComp α β := ⟨by
    rw [P.payH_comp, P.payH_comp, ← Category.assoc, α.down, Category.assoc, β.down,
      Category.assoc]⟩
  hComp_assoc _ _ _ := plift_heq (by simp only [P.compile.assoc]) _ _
  hId_hComp _ := plift_heq (by simp only [P.compile.id_comp]) _ _
  hComp_hId _ := plift_heq (by simp only [P.compile.comp_id]) _ _
  vComp_assoc _ _ _ := plift_heq (by simp only [P.host.assoc]) _ _
  vId_vComp _ := plift_heq (by simp only [P.host.id_comp]) _ _
  vComp_vId _ := plift_heq (by simp only [P.host.comp_id]) _ _
  interchange _ _ _ _ := Subsingleton.elim _ _
  hComp_vId _ _ := Subsingleton.elim _ _
  vComp_hId _ _ := Subsingleton.elim _ _
  hId_id _ := Subsingleton.elim _ _

/-- **Proposition 7.8(a)**: `𝒫` has at most one square on any boundary. That it is a strict double
category is the definition `double`, whose fields prove the laws. -/
theorem Runtimes.subsingleton_sq {A B C D : Env} (f : P.compile.Hom A B) (f' : P.compile.Hom C D)
    (v : P.host.Hom A C) (v' : P.host.Hom B D) : Subsingleton (P.double.Sq f f' v v') :=
  inferInstanceAs (Subsingleton (PLift _))

/-- Definition 7.3(iv): there is a square exactly when the two boundary paths agree on the byte
payload. -/
theorem Runtimes.nonempty_sq_iff {A B C D : Env} (f : P.compile.Hom A B) (f' : P.compile.Hom C D)
    (v : P.host.Hom A C) (v' : P.host.Hom B D) :
    Nonempty (P.double.Sq f f' v v') ↔ P.payC f ≫ P.payH v' = P.payH v ≫ P.payC f' :=
  ⟨fun ⟨h⟩ => h.down, fun h => ⟨⟨h⟩⟩⟩

/-- Two squares of `𝒫` on equal boundaries are equal. -/
lemma Runtimes.sq_heq {A B C D : Env} {f₁ f₂ : P.compile.Hom A B} {g₁ g₂ : P.compile.Hom C D}
    {v₁ v₂ : P.host.Hom A C} {w₁ w₂ : P.host.Hom B D} (hf : f₁ = f₂) (hg : g₁ = g₂) (hv : v₁ = v₂)
    (hw : w₁ = w₂) (a : P.double.Sq f₁ g₁ v₁ w₁) (b : P.double.Sq f₂ g₂ v₂ w₂) : HEq a b := by
  subst hf hg hv hw
  exact heq_of_eq ((P.subsingleton_sq _ _ _ _).elim _ _)

variable {P}

/-- **Proposition 7.8(b), companions.** A host-class arrow `v : A → C` has a companion if and only
if some compile-class arrow `A ⇒ C` has payload map `U(v)`. -/
theorem Runtimes.nonempty_companion_iff {A C : Env} (v : P.host.Hom A C) :
    Nonempty (P.double.Companion v) ↔ ∃ f : P.compile.Hom A C, P.payC f = P.payH v := by
  constructor
  · rintro ⟨c⟩
    have : P.payC c.f ≫ P.payH (P.host.id C) = P.payH v ≫ P.payC (P.compile.id C) := c.α.down
    exact ⟨c.f, by rwa [P.payH_id, P.payC_id, Category.comp_id, Category.comp_id] at this⟩
  · rintro ⟨f, hf⟩
    have h1 : P.payC f ≫ P.payH (P.host.id C) = P.payH v ≫ P.payC (P.compile.id C) := by
      rw [P.payH_id, P.payC_id, hf]
    have h2 : P.payC (P.compile.id A) ≫ P.payH v = P.payH (P.host.id A) ≫ P.payC f := by
      rw [P.payH_id, P.payC_id, hf]
    exact ⟨⟨f, ⟨h1⟩, ⟨h2⟩, P.sq_heq (P.compile.id_comp f) (P.compile.comp_id f) rfl rfl _ _,
      P.sq_heq rfl rfl (P.host.id_comp v) (P.host.comp_id v) _ _⟩⟩

lemma Runtimes.nonempty_conjoint_iff_inverse {A C : Env} (v : P.host.Hom A C) :
    Nonempty (P.double.Conjoint v) ↔ ∃ g : P.compile.Hom C A,
      P.payC g ≫ P.payH v = 𝟙 _ ∧ P.payH v ≫ P.payC g = 𝟙 _ := by
  constructor
  · rintro ⟨c⟩
    have h1 : P.payC c.g ≫ P.payH v = P.payH (P.host.id C) ≫ P.payC (P.compile.id C) := c.α.down
    have h2 : P.payC (P.compile.id A) ≫ P.payH (P.host.id A) = P.payH v ≫ P.payC c.g := c.β.down
    rw [P.payH_id, P.payC_id, Category.comp_id] at h1 h2
    exact ⟨c.g, h1, h2.symm⟩
  · rintro ⟨g, h1, h2⟩
    have h3 : P.payC g ≫ P.payH v = P.payH (P.host.id C) ≫ P.payC (P.compile.id C) := by
      rw [P.payH_id, P.payC_id, h1, Category.comp_id]
    have h4 : P.payC (P.compile.id A) ≫ P.payH (P.host.id A) = P.payH v ≫ P.payC g := by
      rw [P.payH_id, P.payC_id, h2, Category.comp_id]
    exact ⟨⟨g, ⟨h3⟩, ⟨h4⟩, P.sq_heq (P.compile.comp_id g) (P.compile.id_comp g) rfl rfl _ _,
      P.sq_heq rfl rfl (P.host.comp_id v) (P.host.id_comp v) _ _⟩⟩

/-- **Proposition 7.8(b), conjoints.** A host-class arrow `v : A → C` has a conjoint if and only if
`U(v)` is a bijection and some compile-class arrow `C ⇒ A` has payload map `U(v)⁻¹`. -/
theorem Runtimes.nonempty_conjoint_iff {A C : Env} (v : P.host.Hom A C) :
    Nonempty (P.double.Conjoint v) ↔ ∃ hb : Function.Bijective (P.payH v),
      ∃ g : P.compile.Hom C A, P.payC g = (Equiv.ofBijective _ hb).symm := by
  rw [nonempty_conjoint_iff_inverse]
  constructor
  · rintro ⟨g, h1, h2⟩
    have hb : Function.Bijective (P.payH v) :=
      Function.bijective_iff_has_inverse.2 ⟨P.payC g, congrFun h2, congrFun h1⟩
    refine ⟨hb, g, funext fun x => ?_⟩
    rw [Equiv.eq_symm_apply]
    exact congrFun h1 x
  · rintro ⟨hb, g, hg⟩
    refine ⟨g, funext fun x => ?_, funext fun x => ?_⟩
    · rw [hg]; exact (Equiv.ofBijective _ hb).apply_symm_apply x
    · rw [hg]; exact (Equiv.ofBijective _ hb).symm_apply_apply x

/-- **Proposition 7.8(c).** `𝒫` is fibrant if and only if every host-class arrow has a companion and
a conjoint. The paper cites Shulman's Theorem A.2 for this. Here it is proved for `𝒫`: the filler
of a niche `f, M, g` is `f_! ≫ M ≫ g*`, with the companion of `f` and the conjoint of `g`. -/
theorem Runtimes.fibrant_iff_companion_conjoint : P.double.Fibrant ↔
    ∀ {A C : Env} (v : P.host.Hom A C),
      Nonempty (P.double.Companion v) ∧ Nonempty (P.double.Conjoint v) := by
  constructor
  · intro hF A C v
    constructor
    · -- fill the niche `v, id_C, id_C`
      obtain ⟨N, α, -⟩ := hF v (P.compile.id C) (P.host.id C)
      have h : P.payC N ≫ P.payH (P.host.id C) = P.payH v ≫ P.payC (P.compile.id C) := α.down
      rw [P.payH_id, P.payC_id, Category.comp_id, Category.comp_id] at h
      exact (nonempty_companion_iff v).2 ⟨N, h⟩
    · -- fill the niche `id_C, id_C, v`
      obtain ⟨N, α, hα⟩ := hF (P.host.id C) (P.compile.id C) v
      have h : P.payC N ≫ P.payH v = P.payH (P.host.id C) ≫ P.payC (P.compile.id C) := α.down
      rw [P.payH_id, P.payC_id, Category.comp_id] at h
      have hβ : P.payC (P.compile.id A) ≫ P.payH (P.host.comp (P.host.id A) v) =
          P.payH (P.host.comp v (P.host.id C)) ≫ P.payC (P.compile.id C) := by
        rw [P.payC_id, P.payC_id, P.payH_comp, P.payH_comp, P.payH_id, P.payH_id]
        simp only [Category.id_comp, Category.comp_id]
      obtain ⟨γ, -, -⟩ := hα v (P.host.id A) (P.compile.id A) ⟨hβ⟩
      have h' : P.payC (P.compile.id A) ≫ P.payH (P.host.id A) = P.payH v ≫ P.payC N := γ.down
      rw [P.payH_id, P.payC_id, Category.comp_id] at h'
      exact (nonempty_conjoint_iff_inverse v).2 ⟨N, h, h'.symm⟩
  · intro h A B C D (f : P.host.Hom A C) (M : P.compile.Hom C D) (g : P.host.Hom B D)
    obtain ⟨F, hF⟩ := (nonempty_companion_iff f).1 (h f).1
    obtain ⟨G, hG1, hG2⟩ := (nonempty_conjoint_iff_inverse g).1 (h g).2
    have e : P.payC (P.compile.comp F (P.compile.comp M G)) = P.payH f ≫ P.payC M ≫ P.payC G := by
      rw [P.payC_comp, P.payC_comp, hF]
    have hα : P.payC (P.compile.comp F (P.compile.comp M G)) ≫ P.payH g =
        P.payH f ≫ P.payC M := by
      rw [e, Category.assoc, Category.assoc, hG1, Category.comp_id]
    refine ⟨P.compile.comp F (P.compile.comp M G), ⟨hα⟩, ?_⟩
    intro A' B' (h : P.host.Hom A' A) (k : P.host.Hom B' B) (N' : P.compile.Hom A' B') β
    have hβ : P.payC N' ≫ P.payH (P.host.comp k g) = P.payH (P.host.comp h f) ≫ P.payC M := β.down
    have hγ : P.payC N' ≫ P.payH k =
        P.payH h ≫ P.payC (P.compile.comp F (P.compile.comp M G)) := by
      rw [P.payH_comp, P.payH_comp] at hβ
      calc P.payC N' ≫ P.payH k = (P.payC N' ≫ P.payH k ≫ P.payH g) ≫ P.payC G := by
            simp only [Category.assoc, hG2, Category.comp_id]
        _ = _ := by rw [hβ, e]; simp only [Category.assoc]
    exact ⟨⟨hγ⟩, (P.subsingleton_sq _ _ _ _).elim _ _,
      fun _ _ => (P.subsingleton_sq _ _ _ _).elim _ _⟩

/-- **Proposition 7.8(c) with the conditions of (b)**: `𝒫` is fibrant if and only if for every
host-class arrow `v : A → C` some compile-class arrow `A ⇒ C` has payload map `U(v)`, `U(v)` is a
bijection, and some compile-class arrow `C ⇒ A` has payload map `U(v)⁻¹`. -/
theorem Runtimes.fibrant_iff : P.double.Fibrant ↔ ∀ {A C : Env} (v : P.host.Hom A C),
    (∃ f : P.compile.Hom A C, P.payC f = P.payH v) ∧
      ∃ hb : Function.Bijective (P.payH v),
        ∃ g : P.compile.Hom C A, P.payC g = (Equiv.ofBijective _ hb).symm := by
  rw [fibrant_iff_companion_conjoint]
  exact ⟨fun h A C v => ⟨(nonempty_companion_iff v).1 (h v).1, (nonempty_conjoint_iff v).1 (h v).2⟩,
    fun h A C v => ⟨(nonempty_companion_iff v).2 (h v).1, (nonempty_conjoint_iff v).2 (h v).2⟩⟩

/-- In a fibrant `𝒫` every host-class arrow has a bijective payload map. -/
theorem Runtimes.bijective_of_fibrant (h : P.double.Fibrant) {A C : Env} (v : P.host.Hom A C) :
    Function.Bijective (P.payH v) := (fibrant_iff.1 h v).2.1

/-- Without a compile-class arrow `C ⇒ A`, a host-class arrow `A → C` has no conjoint. -/
theorem Runtimes.isEmpty_conjoint {A C : Env} (v : P.host.Hom A C)
    (h : IsEmpty (P.compile.Hom C A)) : IsEmpty (P.double.Conjoint v) := ⟨fun c => h.false c.g⟩

/-- Without a compile-class arrow `A ⇒ C`, a host-class arrow `A → C` has no companion. -/
theorem Runtimes.isEmpty_companion {A C : Env} (v : P.host.Hom A C)
    (h : IsEmpty (P.compile.Hom A C)) : IsEmpty (P.double.Companion v) := ⟨fun c => h.false c.f⟩

/-- The consequence drawn after Proposition 7.8. If some host-class arrow joins two runtimes and
the compile-class arrows go in at most one direction between them, `𝒫` is not fibrant. Drawing the
host-class arrow the other way exchanges the roles of companion and conjoint. -/
theorem Runtimes.not_fibrant {A C : Env} (v : P.host.Hom A C)
    (h : IsEmpty (P.compile.Hom C A) ∨ IsEmpty (P.compile.Hom A C)) : ¬ P.double.Fibrant := by
  intro hF
  obtain ⟨⟨c⟩, ⟨c'⟩⟩ := fibrant_iff_companion_conjoint.1 hF v
  exact h.elim (fun h => h.false c'.g) fun h => h.false c.f

end Runtimes

end Eliminability
