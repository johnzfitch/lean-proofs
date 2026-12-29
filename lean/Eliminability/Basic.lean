/-
"On the Eliminability of Isomorphic Intermediate Representations in Polyglot Runtime Boundaries",
Section 2: the category `Rep` of runtime representations, the byte-payload functor `U`, payload
isomorphisms, and the cost vectors.

`CostModel` records what the theorems of the paper use of `Rep`: a category, the functor `U` to
sets of byte sequences, and an additive cost in `ℕ³`. `MemoryOps.model` builds `Rep` as in
Definition 2.1, with sequences of memory operations as morphisms and concatenation as composition,
and shows that it is a `CostModel`. The theorems are stated for every `CostModel`.
-/
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Lattice.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Eliminability

open CategoryTheory

universe v u w

/-! ### Bytes and payloads -/

/-- A byte. -/
abbrev Byte := Fin 256

/-- Finite byte sequences. -/
abbrev Bytes := List Byte

/-- Objects of the category `ByteSeq` of Definition 2.2: sets of finite byte sequences. -/
@[ext] structure ByteSeq where
  /-- the byte sequences in the set -/
  carrier : Set Bytes

/-- Morphisms of `ByteSeq` are functions. -/
instance : Category ByteSeq where
  Hom A B := A.carrier → B.carrier
  id _ := id
  comp f g := g ∘ f

@[simp] lemma ByteSeq.id_apply (A : ByteSeq) (x : A.carrier) : (𝟙 A : A ⟶ A) x = x := rfl

@[simp] lemma ByteSeq.comp_apply {A B C : ByteSeq} (f : A ⟶ B) (g : B ⟶ C) (x : A.carrier) :
    (f ≫ g) x = g (f x) := rfl

lemma ByteSeq.eqToHom_val {A B : ByteSeq} (h : A = B) (x : A.carrier) :
    ((eqToHom h : A ⟶ B) x : Bytes) = x := by
  subst h; rfl

/-! ### Cost vectors -/

/-- Cost vectors of Definition 2.7: copies, allocations and dispatches, with the componentwise
order. -/
abbrev Cost := Fin 3 → ℕ

/-- Remark 2.8: the componentwise order is partial. `(1,1,0)` and `(1,0,1)` are not comparable. -/
theorem cost_incomparable :
    ¬ (![1, 1, 0] : Cost) ≤ ![1, 0, 1] ∧ ¬ (![1, 0, 1] : Cost) ≤ ![1, 1, 0] := by
  decide

/-- Remark 2.8: the scalar cost `α₁ · copies + α₂ · allocs + α₃ · dispatches`. -/
def scalarCost (α : Fin 3 → ℝ) (c : Cost) : ℝ := ∑ i, α i * c i

/-- Remark 2.8: for positive weights the scalar cost is strictly monotone, so a componentwise
reduction reduces every such scalar cost. -/
theorem scalarCost_strictMono {α : Fin 3 → ℝ} (hα : ∀ i, 0 < α i) : StrictMono (scalarCost α) := by
  intro c c' h
  obtain ⟨h1, i, hi⟩ := Pi.lt_def.1 h
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1 j) (hα j).le
  · exact mul_lt_mul_of_pos_left (by exact_mod_cast hi) (hα i)

/-- `(1,0,0) ≤ c` says that `c` counts at least one copy. -/
lemma oneCopy_le_iff {c : Cost} : ![1, 0, 0] ≤ c ↔ 1 ≤ c 0 := by
  simp [Pi.le_def, Fin.forall_fin_succ]

/-! ### The category of representations -/

/-- What the paper uses of the category `Rep`: the byte-payload functor `U` (Definition 2.2) and
the cost `R` (Definition 2.7), which is zero on identities and additive on composites. -/
structure CostModel (Rep : Type u) [Category.{v} Rep] where
  /-- the byte-payload functor -/
  U : Rep ⥤ ByteSeq
  /-- the cost vector `R(φ)` -/
  cost : ∀ {A B : Rep}, (A ⟶ B) → Cost
  cost_id : ∀ A : Rep, cost (𝟙 A) = 0
  cost_comp : ∀ {A B C : Rep} (f : A ⟶ B) (g : B ⟶ C), cost (f ≫ g) = cost f + cost g

/-! ### Sequences of operations -/

section Paths

variable {V : Type u} [Quiver.{v} V]

/-- The cost of a sequence of arrows, the sum of the costs of the arrows. -/
def pathCost (c : ∀ {a b : V}, (a ⟶ b) → Cost) : ∀ {a b : V}, Quiver.Path a b → Cost
  | _, _, .nil => 0
  | _, _, .cons p e => pathCost c p + c e

variable (c : ∀ {a b : V}, (a ⟶ b) → Cost)

@[simp] lemma pathCost_nil {a : V} : pathCost c (.nil : Quiver.Path a a) = 0 := by simp [pathCost]

@[simp] lemma pathCost_cons {a b d : V} (p : Quiver.Path a b) (e : b ⟶ d) :
    pathCost c (p.cons e) = pathCost c p + c e := by simp [pathCost]

lemma pathCost_comp {a b : V} (p : Quiver.Path a b) :
    ∀ {d : V} (q : Quiver.Path b d), pathCost c (p.comp q) = pathCost c p + pathCost c q
  | _, .nil => by rw [Quiver.Path.comp_nil, pathCost_nil, add_zero]
  | _, .cons q e => by
    rw [Quiver.Path.comp_cons, pathCost_cons, pathCost_cons, pathCost_comp p q, add_assoc]

/-- The category whose morphisms are finite sequences of arrows, with concatenation as composition,
the payload functor and the cost given by their values on single arrows. -/
def pathModel (F : V ⥤q ByteSeq) : CostModel (Paths V) where
  U := Paths.lift F
  cost {A B} p := pathCost c (a := A) (b := B) p
  cost_id A := pathCost_nil c (a := A)
  cost_comp f g := pathCost_comp c f g

end Paths

/-- What a memory operation is, as far as the cost counts it. -/
inductive OpKind
  | copy | alloc | dispatch | other
  deriving DecidableEq

/-- An operation counts for one copy, one allocation, one dispatch, or nothing. -/
def OpKind.cost : OpKind → Cost
  | .copy => ![1, 0, 0]
  | .alloc => ![0, 1, 0]
  | .dispatch => ![0, 0, 1]
  | .other => 0

/-- Definitions 2.1 and 2.2, the data: representation spaces `V` with memory operations between
them. An operation has a source and a target space, so the state between two operations of a
sequence lies in a space too. Each space is a set of in-memory representations, each representation
carries a byte content, and each operation acts on representations. `act_congr` is the requirement
of Definition 2.2 that representations with the same bytes go to representations with the same
bytes. -/
structure MemoryOps (V : Type u) [Quiver.{v} V] where
  /-- the in-memory representations in a space -/
  Carrier : V → Type w
  /-- the byte content of a representation -/
  bytes : ∀ {a : V}, Carrier a → Bytes
  /-- what an operation counts for -/
  kind : ∀ {a b : V}, (a ⟶ b) → OpKind
  /-- the action of an operation -/
  act : ∀ {a b : V}, (a ⟶ b) → Carrier a → Carrier b
  act_congr : ∀ {a b : V} (e : a ⟶ b) (x y : Carrier a),
    bytes x = bytes y → bytes (act e x) = bytes (act e y)

section MemoryOps

variable {V : Type u} [Quiver.{v} V] (O : MemoryOps.{v, u, w} V)

/-- The action of a sequence of operations on representations. -/
def MemoryOps.run : ∀ {a b : V}, Quiver.Path a b → O.Carrier a → O.Carrier b
  | _, _, .nil => id
  | _, _, .cons p e => O.act e ∘ run p

@[simp] lemma MemoryOps.run_nil {a : V} (x : O.Carrier a) : O.run .nil x = x := by simp [run]

@[simp] lemma MemoryOps.run_cons {a b c : V} (p : Quiver.Path a b) (e : b ⟶ c) (x : O.Carrier a) :
    O.run (p.cons e) x = O.act e (O.run p x) := by simp [run]

lemma MemoryOps.run_comp {a b : V} (p : Quiver.Path a b) (x : O.Carrier a) :
    ∀ {c : V} (q : Quiver.Path b c), O.run (p.comp q) x = O.run q (O.run p x)
  | _, .nil => by rw [Quiver.Path.comp_nil, run_nil]
  | _, .cons q e => by rw [Quiver.Path.comp_cons, run_cons, run_cons, run_comp p x q]

/-- The byte contents that the representations in a space carry, and the function that an
operation induces on them. -/
noncomputable def MemoryOps.payload : V ⥤q ByteSeq where
  obj a := ⟨Set.range (O.bytes (a := a))⟩
  map e := fun x => ⟨O.bytes (O.act e x.2.choose), _, rfl⟩

lemma MemoryOps.payload_map {a b : V} (e : a ⟶ b) (x : O.Carrier a) :
    O.payload.map e ⟨O.bytes x, x, rfl⟩ = ⟨O.bytes (O.act e x), O.act e x, rfl⟩ := by
  apply Subtype.ext
  have h : ∃ y, O.bytes y = O.bytes x := ⟨x, rfl⟩
  exact O.act_congr e _ _ h.choose_spec

/-- Definitions 2.1, 2.2 and 2.7: the category whose morphisms are sequences of memory operations,
with concatenation as composition and the empty sequence as identity, the functor `U`, and the
cost that counts copies, allocations and dispatches. -/
noncomputable def MemoryOps.model : CostModel (Paths V) :=
  pathModel (fun e => (O.kind e).cost) O.payload

/-- `U` sends a sequence of operations to the function it induces on byte contents. -/
theorem MemoryOps.model_map {a b : V} (p : Quiver.Path a b) (x : O.Carrier a) :
    O.model.U.map (X := a) (Y := b) p ⟨O.bytes x, x, rfl⟩ =
      ⟨O.bytes (O.run p x), O.run p x, rfl⟩ := by
  apply Subtype.ext
  induction p with
  | nil => rw [run_nil]; rfl
  | cons p e ih =>
    rw [run_cons]
    exact congrArg Subtype.val ((congrArg (O.payload.map e) (Subtype.ext ih)).trans
      (O.payload_map e _))

end MemoryOps

section CostModel

variable {Rep : Type u} [Category.{v} Rep] (M : CostModel Rep)

/-- Definition 2.7: the cost as a functor to the monoid `(ℕ³, +, 0)`, regarded as a category with
one object. -/
def CostModel.costFunctor : Rep ⥤ SingleObj (Multiplicative Cost) where
  obj _ := SingleObj.star _
  map φ := Multiplicative.ofAdd (M.cost φ)
  map_id A := by rw [M.cost_id]; rfl
  map_comp f g := by rw [M.cost_comp, add_comm]; rfl

/-! ### Section-retraction pairs and payload isomorphisms -/

/-- Definition 2.3: `(φ, σ)` is a section-retraction pair, `U(φ ∘ σ) = id`. -/
def CostModel.IsSectionRetraction {A B : Rep} (φ : A ⟶ B) (σ : B ⟶ A) : Prop :=
  M.U.map (σ ≫ φ) = 𝟙 (M.U.obj B)

/-- Definition 2.3: `φ` is a retraction on the payload. -/
def CostModel.IsPayloadRetraction {A B : Rep} (φ : A ⟶ B) : Prop := ∃ σ, M.IsSectionRetraction φ σ

/-- Remark 2.4 (idempotency): `U(φ ∘ σ ∘ φ) = U(φ)`. -/
theorem CostModel.idempotent {A B : Rep} {φ : A ⟶ B} {σ : B ⟶ A} (h : M.IsSectionRetraction φ σ) :
    M.U.map (φ ≫ σ ≫ φ) = M.U.map φ := by
  rw [M.U.map_comp, show M.U.map (σ ≫ φ) = 𝟙 _ from h, Category.comp_id]

/-- Definition 2.5: `φ` is a payload isomorphism if `U(φ) = id`. For this the two spaces must
carry the same set of byte contents, and the equation is read along that equality. -/
def CostModel.PayloadIso {A B : Rep} (φ : A ⟶ B) : Prop :=
  ∃ h : M.U.obj A = M.U.obj B, M.U.map φ = eqToHom h

/-- `φ` changes no byte: every content is sent to the same byte sequence. -/
def CostModel.PreservesBytes {A B : Rep} (φ : A ⟶ B) : Prop :=
  ∀ x : (M.U.obj A).carrier, (((M.U.map φ : M.U.obj A ⟶ M.U.obj B) x :
    (M.U.obj B).carrier) : Bytes) = x

/-- The last sentence of Definition 2.2: `U(φ) = id` exactly when `φ` preserves the byte content and
the two spaces carry the same set of contents. -/
theorem CostModel.payloadIso_iff {A B : Rep} (φ : A ⟶ B) :
    M.PayloadIso φ ↔ M.U.obj A = M.U.obj B ∧ M.PreservesBytes φ := by
  constructor
  · rintro ⟨h, e⟩
    refine ⟨h, fun x => ?_⟩
    rw [e, ByteSeq.eqToHom_val]
  · rintro ⟨h, e⟩
    refine ⟨h, funext fun x => Subtype.ext ?_⟩
    rw [ByteSeq.eqToHom_val]
    exact e x

variable {M}

lemma CostModel.payloadIso_endo {A : Rep} {φ : A ⟶ A} : M.PayloadIso φ ↔ M.U.map φ = 𝟙 _ :=
  ⟨fun ⟨_, e⟩ => by simpa using e, fun e => ⟨rfl, by simpa using e⟩⟩

lemma CostModel.PayloadIso.id (A : Rep) : M.PayloadIso (𝟙 A) := payloadIso_endo.2 (M.U.map_id A)

/-- All payload isomorphisms between two spaces have the same image under `U`. -/
lemma CostModel.PayloadIso.map_eq {A B : Rep} {φ ψ : A ⟶ B} (h : M.PayloadIso φ)
    (h' : M.PayloadIso ψ) : M.U.map φ = M.U.map ψ := by
  obtain ⟨_, e⟩ := h
  obtain ⟨_, e'⟩ := h'
  rw [e, e']

/-- Remark 2.6, two-out-of-three: composites of payload isomorphisms. -/
theorem CostModel.PayloadIso.comp {A B C : Rep} {φ : A ⟶ B} {ψ : B ⟶ C} (h : M.PayloadIso φ)
    (h' : M.PayloadIso ψ) : M.PayloadIso (φ ≫ ψ) := by
  obtain ⟨a, e⟩ := h
  obtain ⟨b, e'⟩ := h'
  exact ⟨a.trans b, by rw [M.U.map_comp, e, e', eqToHom_trans]⟩

/-- Remark 2.6, two-out-of-three: `U(φ)` and `U(ψ ∘ φ)` are identities, so `U(ψ)` is. -/
theorem CostModel.PayloadIso.of_comp_left {A B C : Rep} {φ : A ⟶ B} {ψ : B ⟶ C} (h : M.PayloadIso φ)
    (h' : M.PayloadIso (φ ≫ ψ)) : M.PayloadIso ψ := by
  obtain ⟨a, e⟩ := h
  obtain ⟨b, e'⟩ := h'
  refine ⟨a.symm.trans b, ?_⟩
  rw [M.U.map_comp, e] at e'
  rw [← cancel_epi (eqToHom a), e', eqToHom_trans]

/-- Remark 2.6, two-out-of-three: `U(ψ)` and `U(ψ ∘ φ)` are identities, so `U(φ)` is. -/
theorem CostModel.PayloadIso.of_comp_right {A B C : Rep} {φ : A ⟶ B} {ψ : B ⟶ C}
    (h : M.PayloadIso ψ) (h' : M.PayloadIso (φ ≫ ψ)) : M.PayloadIso φ := by
  obtain ⟨a, e⟩ := h
  obtain ⟨b, e'⟩ := h'
  refine ⟨b.trans a.symm, ?_⟩
  rw [M.U.map_comp, e] at e'
  rw [← cancel_mono (eqToHom a), e', eqToHom_trans]

variable (M)

/-! ### The Lawvere metric -/

/-- Definition 2.7: a morphism is nontrivial if its cost is not zero. -/
def CostModel.IsNontrivial {A B : Rep} (φ : A ⟶ B) : Prop := 0 < M.cost φ

/-- Definition 2.7: the least cost `d(A, B)`, taken componentwise. A component is `⊤` when there is
no morphism from `A` to `B`. -/
noncomputable def CostModel.d (A B : Rep) : Fin 3 → ℕ∞ := fun i => ⨅ φ : A ⟶ B, (M.cost φ i : ℕ∞)

lemma CostModel.d_le {A B : Rep} (φ : A ⟶ B) (i : Fin 3) : M.d A B i ≤ M.cost φ i :=
  iInf_le (fun φ : A ⟶ B => (M.cost φ i : ℕ∞)) φ

/-- Definition 2.7: `d(A, B)` is infinite exactly when there is no morphism. -/
theorem CostModel.d_eq_top_iff {A B : Rep} (i : Fin 3) : M.d A B i = ⊤ ↔ IsEmpty (A ⟶ B) :=
  ENat.iInf_natCast_eq_top

/-- Definition 2.7: `d(T, T) = 0`. -/
theorem CostModel.d_self (A : Rep) : M.d A A = 0 := by
  funext i
  have h := M.d_le (𝟙 A) i
  rw [M.cost_id] at h
  simpa using h

/-- Definition 2.7: the triangle inequality, in each component. -/
theorem CostModel.d_triangle (A B C : Rep) : M.d A C ≤ M.d A B + M.d B C := by
  intro i
  rw [Pi.add_apply]
  rcases isEmpty_or_nonempty (A ⟶ B) with h | h
  · rw [(M.d_eq_top_iff i).2 h, top_add]; exact le_top
  rcases isEmpty_or_nonempty (B ⟶ C) with h' | h'
  · rw [(M.d_eq_top_iff i).2 h', add_top]; exact le_top
  obtain ⟨φ, hφ⟩ : ∃ φ : A ⟶ B, (M.cost φ i : ℕ∞) = M.d A B i := ENat.exists_eq_iInf _
  obtain ⟨ψ, hψ⟩ : ∃ ψ : B ⟶ C, (M.cost ψ i : ℕ∞) = M.d B C i := ENat.exists_eq_iInf _
  have := M.d_le (φ ≫ ψ) i
  rw [M.cost_comp, Pi.add_apply, Nat.cast_add] at this
  rwa [← hφ, ← hψ]

end CostModel

/-- Remark 2.4 for operation sequences: `φ(σ(φ(x)))` has the same bytes as `φ(x)`. -/
theorem MemoryOps.idempotent_bytes {V : Type u} [Quiver.{v} V] (O : MemoryOps.{v, u, w} V) {a b : V}
    (φ : Quiver.Path a b) (σ : Quiver.Path b a)
    (h : O.model.IsSectionRetraction (A := a) (B := b) φ σ) (x : O.Carrier a) :
    O.bytes (O.run φ (O.run σ (O.run φ x))) = O.bytes (O.run φ x) := by
  have h1 := congrFun (O.model.idempotent h) ⟨O.bytes x, x, rfl⟩
  have h2 := (O.model_map (φ.comp (σ.comp φ)) x).symm.trans (h1.trans (O.model_map φ x))
  simpa only [run_comp] using congrArg Subtype.val h2

/-! ### Isomorphisms, two-out-of-six, and counterexamples -/

/-- Remark 2.6, the two-out-of-three property of isomorphisms, in any category. -/
theorem two_out_of_three_iso {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (IsIso f → IsIso g → IsIso (f ≫ g)) ∧ (IsIso f → IsIso (f ≫ g) → IsIso g) ∧
      (IsIso g → IsIso (f ≫ g) → IsIso f) :=
  ⟨fun _ _ => inferInstance, fun _ _ => IsIso.of_isIso_comp_left f g,
    fun _ _ => IsIso.of_isIso_comp_right f g⟩

/-- Remark 2.6, the two-out-of-six property of isomorphisms, in any category. -/
theorem two_out_of_six {C : Type u} [Category.{v} C] {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) (hfg : IsIso (f ≫ g)) (hgh : IsIso (g ≫ h)) :
    IsIso f ∧ IsIso g ∧ IsIso h ∧ IsIso (f ≫ g ≫ h) := by
  have h1 : inv (f ≫ g) ≫ f ≫ g = 𝟙 _ := IsIso.inv_hom_id _
  have h2 : g ≫ h ≫ inv (g ≫ h) = 𝟙 _ := by rw [← Category.assoc, IsIso.hom_inv_id]
  have hg : IsIso g := by
    have e : inv (f ≫ g) ≫ f = h ≫ inv (g ≫ h) := by
      calc inv (f ≫ g) ≫ f = (inv (f ≫ g) ≫ f) ≫ g ≫ h ≫ inv (g ≫ h) := by
            rw [h2, Category.comp_id]
        _ = (inv (f ≫ g) ≫ f ≫ g) ≫ h ≫ inv (g ≫ h) := by simp only [Category.assoc]
        _ = h ≫ inv (g ≫ h) := by rw [h1, Category.id_comp]
    exact ⟨h ≫ inv (g ≫ h), h2, by rw [← e, Category.assoc, h1]⟩
  have hf : IsIso f := IsIso.of_isIso_comp_right f g
  have hh : IsIso h := IsIso.of_isIso_comp_left g h
  exact ⟨hf, hg, hh, inferInstance⟩

/-- Remark 2.6 for the payload: if `U(ψ ∘ φ)` and `U(χ ∘ ψ)` are isomorphisms, then so are `U(φ)`,
`U(ψ)`, `U(χ)` and `U(χ ∘ ψ ∘ φ)`. -/
theorem CostModel.two_out_of_six {Rep : Type u} [Category.{v} Rep] (M : CostModel Rep)
    {A B C D : Rep} (φ : A ⟶ B) (ψ : B ⟶ C) (χ : C ⟶ D) (h : IsIso (M.U.map (φ ≫ ψ)))
    (h' : IsIso (M.U.map (ψ ≫ χ))) :
    IsIso (M.U.map φ) ∧ IsIso (M.U.map ψ) ∧ IsIso (M.U.map χ) ∧ IsIso (M.U.map (φ ≫ ψ ≫ χ)) := by
  rw [M.U.map_comp] at h h'
  simpa only [Functor.map_comp] using Eliminability.two_out_of_six _ _ _ h h'

/-- A model for examples: the spaces are sets of byte sequences, the morphisms are functions, and
nothing costs anything. -/
def functionModel : CostModel ByteSeq where
  U := 𝟭 _
  cost _ := 0
  cost_id _ := rfl
  cost_comp _ _ := rfl

/-- All byte sequences. -/
def allBytes : ByteSeq := ⟨Set.univ⟩

/-- Reversal of the byte order. -/
def reversal : allBytes ⟶ allBytes := fun x => ⟨x.1.reverse, trivial⟩

lemma reversal_comp_reversal : reversal ≫ reversal = 𝟙 allBytes :=
  funext fun x => Subtype.ext (List.reverse_reverse x.1)

lemma reversal_ne_id : reversal ≠ 𝟙 allBytes := fun h => by
  have := congrArg Subtype.val (congrFun h ⟨[0, 1], trivial⟩)
  exact absurd this (by decide)

/-- Remark 2.6: identities do not satisfy two-out-of-six. If `φ`, `ψ`, `χ` each reverse the byte
order, both adjacent composites preserve the payload, and none of the three does. -/
theorem reversal_counterexample :
    functionModel.PayloadIso (reversal ≫ reversal) ∧ ¬ functionModel.PayloadIso reversal := by
  refine ⟨CostModel.payloadIso_endo.2 reversal_comp_reversal, fun h => reversal_ne_id ?_⟩
  exact CostModel.payloadIso_endo.1 h

/-- Definition 2.5 asks for more than an isomorphism of contents: reversal is one, and it changes
the bytes. -/
theorem reversal_isIso : IsIso (functionModel.U.map reversal) :=
  ⟨reversal, reversal_comp_reversal, reversal_comp_reversal⟩

/-- The last sentence of Definition 2.2 needs equal sets of contents. The inclusion of `{[]}` in
the set of all byte sequences preserves every byte, and `U` of it is not an identity. -/
theorem preservesBytes_not_payloadIso : ∃ (A B : ByteSeq) (φ : A ⟶ B),
    functionModel.PreservesBytes φ ∧ ¬ functionModel.PayloadIso φ := by
  refine ⟨⟨{[]}⟩, allBytes, fun x => ⟨x.1, trivial⟩, fun x => rfl, fun ⟨h, _⟩ => ?_⟩
  have h1 : ({[]} : Set Bytes) = Set.univ := congrArg ByteSeq.carrier h
  have h2 : ([0] : Bytes) ∈ ({[]} : Set Bytes) := h1 ▸ trivial
  exact absurd h2 (by simp)

/-- With "changes no byte" in place of `U(φ) = id`, two-out-of-three fails: the inclusion `φ` of
`{[]}` in all byte sequences and the composite with the constant map `ψ` to `[]` change no byte,
and `ψ` does. -/
theorem preservesBytes_not_two_out_of_three : ∃ (A B C : ByteSeq) (φ : A ⟶ B) (ψ : B ⟶ C),
    functionModel.PreservesBytes φ ∧ functionModel.PreservesBytes (φ ≫ ψ) ∧
      ¬ functionModel.PreservesBytes ψ := by
  refine ⟨⟨{[]}⟩, allBytes, allBytes, fun x => ⟨x.1, trivial⟩, fun _ => ⟨[], trivial⟩,
    fun x => rfl, fun x => x.2.symm, fun h => ?_⟩
  exact absurd (h ⟨[0], trivial⟩) (by decide)

/-- Two runtimes, for the example below. -/
inductive Side
  | left | right

/-- One transfer in each direction. -/
inductive Transfer : Side → Side → Type
  | forth : Transfer .left .right
  | back : Transfer .right .left

instance : Quiver Side := ⟨Transfer⟩

/-- The transfer to the right copies, allocates and makes a call. The transfer back copies and makes
a call. -/
def Transfer.cost : ∀ {a b : Side}, Transfer a b → Cost
  | _, _, .forth => ![1, 1, 1]
  | _, _, .back => ![1, 0, 1]

/-- Remark 2.9: `d(x, y) ≠ d(y, x)` is possible, also when both are finite. In the example the least
costs are those of the two single transfers. -/
theorem d_not_symmetric : ∃ M : CostModel (Paths Side),
    M.d Side.left Side.right ≠ M.d Side.right Side.left ∧
    (∀ i, M.d Side.left Side.right i = ((![1, 1, 1] : Cost) i : ℕ∞)) ∧
      ∀ i, M.d Side.right Side.left i = ((![1, 0, 1] : Cost) i : ℕ∞) := by
  let M : CostModel (Paths Side) := pathModel (V := Side) (fun e => Transfer.cost e)
    { obj := fun _ => allBytes, map := fun _ => 𝟙 _ }
  have key : ∀ {a b : Side} (e : Transfer a b) (i : Fin 3), a ≠ b →
      M.d a b i = (e.cost i : ℕ∞) := by
    intro a b e i hab
    refine le_antisymm ((M.d_le (A := a) (B := b) (Quiver.Path.nil.cons e) i).trans ?_)
      (le_iInf fun p => ?_)
    · change ((pathCost _ (Quiver.Path.nil.cons _) i : ℕ) : ℕ∞) ≤ _
      rw [pathCost_cons, pathCost_nil, zero_add]
    · change _ ≤ ((pathCost _ _ i : ℕ) : ℕ∞)
      change Quiver.Path a b at p
      cases p with
      | nil => exact absurd rfl hab
      | cons q e' =>
        rw [pathCost_cons]
        refine Nat.cast_le.2 (le_trans (le_of_eq ?_) (Nat.le_add_left _ _))
        cases e <;> cases e' <;> rfl
  have h1 : ∀ i, M.d Side.left Side.right i = _ := fun i => key .forth i (by simp)
  have h2 : ∀ i, M.d Side.right Side.left i = _ := fun i => key .back i (by simp)
  refine ⟨M, fun h => ?_, h1, h2⟩
  have h3 := (h1 1).symm.trans ((congrFun h 1).trans (h2 1))
  exact absurd (Nat.cast_injective h3) (by decide)

end Eliminability
