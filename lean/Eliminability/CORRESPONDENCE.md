# On the Eliminability of Isomorphic Intermediate Representations in Polyglot Runtime Boundaries: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`eliminability`](https://github.com/johnzfitch/eliminability). `README.md` in this
folder says where the two differ.

## Definition 2.1 (The category Rep)

Objects are spaces of in-memory representations. Morphisms are sequences of memory operations, equal when the sequences are. Composition is concatenation and the identity is the empty sequence. `Paths V` is the category of paths in a quiver `V`, and here an arrow of `V` is one memory operation. The theorems below are stated for every `CostModel`.

```lean
-- Basic.lean
structure CostModel (Rep : Type u) [Category.{v} Rep] where
  /-- the byte-payload functor -/
  U : Rep ⥤ ByteSeq
  /-- the cost vector `R(φ)` -/
  cost : ∀ {A B : Rep}, (A ⟶ B) → Cost
  cost_id : ∀ A : Rep, cost (𝟙 A) = 0
  cost_comp : ∀ {A B C : Rep} (f : A ⟶ B) (g : B ⟶ C), cost (f ≫ g) = cost f + cost g

inductive OpKind
  | copy | alloc | dispatch | other
  deriving DecidableEq

def OpKind.cost : OpKind → Cost
  | .copy => ![1, 0, 0]
  | .alloc => ![0, 1, 0]
  | .dispatch => ![0, 0, 1]
  | .other => 0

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

def MemoryOps.run : ∀ {a b : V}, Quiver.Path a b → O.Carrier a → O.Carrier b
  | _, _, .nil => id
  | _, _, .cons p e => O.act e ∘ run p

def pathCost (c : ∀ {a b : V}, (a ⟶ b) → Cost) : ∀ {a b : V}, Quiver.Path a b → Cost
  | _, _, .nil => 0
  | _, _, .cons p e => pathCost c p + c e

def pathModel (F : V ⥤q ByteSeq) : CostModel (Paths V) where
  U := Paths.lift F
  cost {A B} p := pathCost c (a := A) (b := B) p
  cost_id A := pathCost_nil c (a := A)
  cost_comp f g := pathCost_comp c f g

noncomputable def MemoryOps.model : CostModel (Paths V) :=
  pathModel (fun e => (O.kind e).cost) O.payload
```

## Definition 2.2 (The byte-payload functor)

`ByteSeq` has sets of finite byte sequences as objects and functions as morphisms. `U` sends a space to the set of contents that its representations carry, and a morphism to the function it induces on contents. `U(φ) = id` if and only if `φ` preserves the byte content exactly and its source and target have the same set of contents. The last theorem shows that the second condition is needed.

```lean
-- Basic.lean
abbrev Byte := Fin 256

abbrev Bytes := List Byte

@[ext] structure ByteSeq where
  /-- the byte sequences in the set -/
  carrier : Set Bytes

noncomputable def MemoryOps.payload : V ⥤q ByteSeq where
  obj a := ⟨Set.range (O.bytes (a := a))⟩
  map e := fun x => ⟨O.bytes (O.act e x.2.choose), _, rfl⟩

theorem MemoryOps.model_map {a b : V} (p : Quiver.Path a b) (x : O.Carrier a) :
    O.model.U.map (X := a) (Y := b) p ⟨O.bytes x, x, rfl⟩ =
      ⟨O.bytes (O.run p x), O.run p x, rfl⟩

def CostModel.PreservesBytes {A B : Rep} (φ : A ⟶ B) : Prop :=
  ∀ x : (M.U.obj A).carrier, (((M.U.map φ : M.U.obj A ⟶ M.U.obj B) x :
    (M.U.obj B).carrier) : Bytes) = x

theorem CostModel.payloadIso_iff {A B : Rep} (φ : A ⟶ B) :
    M.PayloadIso φ ↔ M.U.obj A = M.U.obj B ∧ M.PreservesBytes φ

def functionModel : CostModel ByteSeq where
  U := 𝟭 _
  cost _ := 0
  cost_id _ := rfl
  cost_comp _ _ := rfl

def allBytes : ByteSeq := ⟨Set.univ⟩

theorem preservesBytes_not_payloadIso : ∃ (A B : ByteSeq) (φ : A ⟶ B),
    functionModel.PreservesBytes φ ∧ ¬ functionModel.PayloadIso φ
```

## Definition 2.3 (Section-retraction pair)

`(φ, σ)` is a section-retraction pair if `U(φ ∘ σ) = id`. In Lean `σ ≫ φ` means first `σ`, then `φ`.

```lean
-- Basic.lean
def CostModel.IsSectionRetraction {A B : Rep} (φ : A ⟶ B) (σ : B ⟶ A) : Prop :=
  M.U.map (σ ≫ φ) = 𝟙 (M.U.obj B)

def CostModel.IsPayloadRetraction {A B : Rep} (φ : A ⟶ B) : Prop := ∃ σ, M.IsSectionRetraction φ σ
```

## Remark 2.4 (Idempotency)

`U(φ ∘ σ ∘ φ) = U(φ)`, so `φ(σ(φ(x)))` has the same bytes as `φ(x)`.

```lean
-- Basic.lean
theorem CostModel.idempotent {A B : Rep} {φ : A ⟶ B} {σ : B ⟶ A} (h : M.IsSectionRetraction φ σ) :
    M.U.map (φ ≫ σ ≫ φ) = M.U.map φ

theorem MemoryOps.idempotent_bytes {V : Type u} [Quiver.{v} V] (O : MemoryOps.{v, u, w} V) {a b : V}
    (φ : Quiver.Path a b) (σ : Quiver.Path b a)
    (h : O.model.IsSectionRetraction (A := a) (B := b) φ σ) (x : O.Carrier a) :
    O.bytes (O.run φ (O.run σ (O.run φ x))) = O.bytes (O.run φ x)
```

## Definition 2.5 (Payload isomorphism)

`φ` is a payload isomorphism if `U(φ) = id`. This is more than an isomorphism in `ByteSeq`: Base64 encoding is invertible on contents and changes the bytes.

```lean
-- Basic.lean
def CostModel.PayloadIso {A B : Rep} (φ : A ⟶ B) : Prop :=
  ∃ h : M.U.obj A = M.U.obj B, M.U.map φ = eqToHom h
```

```lean
-- Contents.lean
def base64 : Bytes → Bytes
  | [] => []
  | [a] => [sextet (a / 4), sextet (a % 4 * 16), 61, 61]
  | [a, b] => [sextet (a / 4), sextet (a % 4 * 16 + b / 16), sextet (b % 16 * 4), 61]
  | a :: b :: c :: t => sextet (a / 4) :: sextet (a % 4 * 16 + b / 16) ::
      sextet (b % 16 * 4 + c / 64) :: sextet (c % 64) :: base64 t

theorem base64_injective : Function.Injective base64

theorem base64_pair :
    IsIso (functionModel.U.map encode) ∧ ¬ functionModel.PayloadIso encode ∧
    ¬ functionModel.PayloadIso decode ∧ functionModel.PayloadIso (encode ≫ decode)
```

## Remark 2.6 (Two-out-of-three and two-out-of-six)

If two of `U(φ)`, `U(ψ)`, `U(ψ ∘ φ)` are identities, so is the third. The same holds for isomorphisms, which also satisfy two-out-of-six. Identities do not: three reversals of the byte order are a counterexample. The last theorem shows that "changes no byte" in place of `U(φ) = id` does not satisfy two-out-of-three.

```lean
-- Basic.lean
theorem CostModel.PayloadIso.comp {A B C : Rep} {φ : A ⟶ B} {ψ : B ⟶ C} (h : M.PayloadIso φ)
    (h' : M.PayloadIso ψ) : M.PayloadIso (φ ≫ ψ)

theorem CostModel.PayloadIso.of_comp_left {A B C : Rep} {φ : A ⟶ B} {ψ : B ⟶ C} (h : M.PayloadIso φ)
    (h' : M.PayloadIso (φ ≫ ψ)) : M.PayloadIso ψ

theorem CostModel.PayloadIso.of_comp_right {A B C : Rep} {φ : A ⟶ B} {ψ : B ⟶ C}
    (h : M.PayloadIso ψ) (h' : M.PayloadIso (φ ≫ ψ)) : M.PayloadIso φ

theorem two_out_of_three_iso {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (IsIso f → IsIso g → IsIso (f ≫ g)) ∧ (IsIso f → IsIso (f ≫ g) → IsIso g) ∧
      (IsIso g → IsIso (f ≫ g) → IsIso f)

theorem two_out_of_six {C : Type u} [Category.{v} C] {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) (hfg : IsIso (f ≫ g)) (hgh : IsIso (g ≫ h)) :
    IsIso f ∧ IsIso g ∧ IsIso h ∧ IsIso (f ≫ g ≫ h)

theorem CostModel.two_out_of_six {Rep : Type u} [Category.{v} Rep] (M : CostModel Rep)
    {A B C D : Rep} (φ : A ⟶ B) (ψ : B ⟶ C) (χ : C ⟶ D) (h : IsIso (M.U.map (φ ≫ ψ)))
    (h' : IsIso (M.U.map (ψ ≫ χ))) :
    IsIso (M.U.map φ) ∧ IsIso (M.U.map ψ) ∧ IsIso (M.U.map χ) ∧ IsIso (M.U.map (φ ≫ ψ ≫ χ))

def reversal : allBytes ⟶ allBytes := fun x => ⟨x.1.reverse, trivial⟩

theorem reversal_counterexample :
    functionModel.PayloadIso (reversal ≫ reversal) ∧ ¬ functionModel.PayloadIso reversal

theorem preservesBytes_not_two_out_of_three : ∃ (A B C : ByteSeq) (φ : A ⟶ B) (ψ : B ⟶ C),
    functionModel.PreservesBytes φ ∧ functionModel.PreservesBytes (φ ≫ ψ) ∧
      ¬ functionModel.PreservesBytes ψ
```

## Definition 2.7 (Cost-enriched category)

`R` is a strict functor from `Rep` to the monoid `(ℕ³, +, 0)`. The least cost `d(A, B)`, taken componentwise and infinite when there is no morphism, satisfies `d(T, T) = 0` and the triangle inequality.

```lean
-- Basic.lean
abbrev Cost := Fin 3 → ℕ

def CostModel.costFunctor : Rep ⥤ SingleObj (Multiplicative Cost) where
  obj _ := SingleObj.star _
  map φ := Multiplicative.ofAdd (M.cost φ)
  map_id A := by rw [M.cost_id]; rfl
  map_comp f g := by rw [M.cost_comp, add_comm]; rfl

def CostModel.IsNontrivial {A B : Rep} (φ : A ⟶ B) : Prop := 0 < M.cost φ

noncomputable def CostModel.d (A B : Rep) : Fin 3 → ℕ∞ := fun i => ⨅ φ : A ⟶ B, (M.cost φ i : ℕ∞)

theorem CostModel.d_self (A : Rep) : M.d A A = 0

theorem CostModel.d_triangle (A B C : Rep) : M.d A C ≤ M.d A B + M.d B C

theorem CostModel.d_eq_top_iff {A B : Rep} (i : Fin 3) : M.d A B i = ⊤ ↔ IsEmpty (A ⟶ B)
```

## Remark 2.8 (Componentwise ordering)

The componentwise order on `ℕ³` is partial. The scalar costs with positive weights are strictly monotone.

```lean
-- Basic.lean
theorem cost_incomparable :
    ¬ (![1, 1, 0] : Cost) ≤ ![1, 0, 1] ∧ ¬ (![1, 0, 1] : Cost) ≤ ![1, 1, 0]

def scalarCost (α : Fin 3 → ℝ) (c : Cost) : ℝ := ∑ i, α i * c i

theorem scalarCost_strictMono {α : Fin 3 → ℝ} (hα : ∀ i, 0 < α i) : StrictMono (scalarCost α)
```

## Remark 2.9 (Asymmetric costs are natural)

`d(x, y) ≠ d(y, x)` is permitted. Only this is formalized, with an example in which both values are finite.

```lean
-- Basic.lean
inductive Side
  | left | right

inductive Transfer : Side → Side → Type
  | forth : Transfer .left .right
  | back : Transfer .right .left

def Transfer.cost : ∀ {a b : Side}, Transfer a b → Cost
  | _, _, .forth => ![1, 1, 1]
  | _, _, .back => ![1, 0, 1]

theorem d_not_symmetric : ∃ M : CostModel (Paths Side),
    M.d Side.left Side.right ≠ M.d Side.right Side.left ∧
    (∀ i, M.d Side.left Side.right i = ((![1, 1, 1] : Cost) i : ℕ∞)) ∧
      ∀ i, M.d Side.right Side.left i = ((![1, 0, 1] : Cost) i : ℕ∞)
```

## Sections 3.2 and 3.4 (Zero-terminated strings)

A transfer that reads a zero-terminated string cuts the content at its first zero byte. It is a payload isomorphism exactly when no content has a zero byte.

```lean
-- Contents.lean
def cutAtZero (x : Bytes) : Bytes := x.takeWhile (· ≠ 0)

theorem payloadIso_cut_iff {Rep : Type*} [Category* Rep] (M : CostModel Rep) {A B : Rep} (φ : A ⟶ B)
    (hAB : M.U.obj A = M.U.obj B)
    (h : ∀ x : (M.U.obj A).carrier, (((M.U.map φ : M.U.obj A ⟶ M.U.obj B) x :
      (M.U.obj B).carrier) : Bytes) = cutAtZero x) :
    M.PayloadIso φ ↔ ∀ x ∈ (M.U.obj A).carrier, (0 : Byte) ∉ x
```

## Definition 4.1 (Representation chain)

A chain `T₀ → ⋯ → Tₙ` with nontrivial costs, and a payload-isomorphic subsequence. `ComposableArrows Rep n` is a chain of `n` morphisms. The paper's `φ_i, …, φ_j` is given by its ends `a = i - 1` and `b = j`.

```lean
-- Factorization.lean
def factor (S : ComposableArrows Rep n) (k : Fin n) : S.obj k.castSucc ⟶ S.obj k.succ :=
  S.map (homOfLE k.castSucc_lt_succ.le)

def between (S : ComposableArrows Rep n) {a b : Fin (n + 1)} (h : a ≤ b) : S.obj a ⟶ S.obj b :=
  S.map (homOfLE h)

def steps (a b : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun k => a ≤ k.castSucc ∧ k.succ ≤ b

def CostModel.IsChain (S : ComposableArrows Rep n) : Prop := ∀ k, M.IsNontrivial (factor S k)

def CostModel.IsRun (S : ComposableArrows Rep n) (a b : Fin (n + 1)) : Prop :=
  ∀ k ∈ steps a b, M.PayloadIso (factor S k)

def CostModel.minCost (S : ComposableArrows Rep n) {a b : Fin (n + 1)} (h : a < b) : Cost :=
  (steps a b).inf' (steps_nonempty h) fun k => M.cost (factor S k)
```

## Theorem 4.2 (Minimum-Cost Boundary Factorization)

Let `φ_i, …, φ_j` with `j > i` be payload isomorphisms, each with at least one copy, and let `δ` be a direct transfer with `U(δ) = id` and `R(δ) = (1,0,0)`. Then (a) `U(δ) = U(φ_j ∘ ⋯ ∘ φ_i)`; (b) `R(δ) ≤ min_k R(φ_k) < ∑_k R(φ_k)`, and at least `j - i` copies are saved; (c) if every payload isomorphism between the two ends copies, `δ` has the least cost among them.

```lean
-- Factorization.lean
theorem CostModel.factorization (S : ComposableArrows Rep n) {a b : Fin (n + 1)}
    (h : a < b) (hab : (a : ℕ) + 1 < b) (hU : M.IsRun S a b)
    (hcopy : ∀ k ∈ steps a b, 1 ≤ M.cost (factor S k) 0)
    (δ : S.obj a ⟶ S.obj b) (hδU : M.PayloadIso δ) (hδ : M.cost δ = ![1, 0, 0]) :
    M.U.map δ = M.U.map (between S h.le) ∧
    (M.cost δ ≤ M.minCost S h ∧ M.minCost S h < ∑ k ∈ steps a b, M.cost (factor S k)) ∧
    M.cost (between S h.le) = ∑ k ∈ steps a b, M.cost (factor S k) ∧
    M.cost δ 0 + (b - a - 1) ≤ M.cost (between S h.le) 0

theorem CostModel.direct_least {A B : Rep} (δ : A ⟶ B) (hδU : M.PayloadIso δ)
    (hδ : M.cost δ = ![1, 0, 0]) (h : ∀ ψ : A ⟶ B, M.PayloadIso ψ → 1 ≤ M.cost ψ 0) :
    IsLeast {c | ∃ ψ : A ⟶ B, M.PayloadIso ψ ∧ M.cost ψ = c} (M.cost δ)
```

## Text after Theorem 4.2

`(1,0,0) ≤ min_k R(φ_k)` holds exactly when every factor copies. For one bare call and one bare allocation the bound fails. The proof uses only that the composite preserves the payload. A pair such as Base64 encoding and decoding, `base64_pair` above, is an example. The hypothesis of (c) holds when the two spaces live in disjoint address spaces and the payload is not already in place. `one_le_copies` proves this for spaces whose content is read from one memory that only copies change, and `Buffer` is an instance.

```lean
-- Factorization.lean
theorem CostModel.oneCopy_le_minCost_iff {S : ComposableArrows Rep n} {a b : Fin (n + 1)}
    (h : a < b) : ![1, 0, 0] ≤ M.minCost S h ↔ ∀ k ∈ steps a b, 1 ≤ M.cost (factor S k) 0

def uniformModel : CostModel (SingleObj (Multiplicative Cost)) where
  U := (Functor.const _).obj allBytes
  cost φ := Multiplicative.toAdd φ
  cost_id _ := rfl
  cost_comp f g := add_comm (Multiplicative.toAdd g) (Multiplicative.toAdd f)

def ofCost (c : Cost) : SingleObj.star (Multiplicative Cost) ⟶ SingleObj.star _ :=
  Multiplicative.ofAdd c

theorem copy_hypothesis_needed :
    let S := ComposableArrows.mk₂ (ofCost ![0, 0, 1]) (ofCost ![0, 1, 0])
    uniformModel.IsChain S ∧ uniformModel.IsRun S 0 2 ∧
    uniformModel.PayloadIso (ofCost ![1, 0, 0]) ∧
    ¬ uniformModel.cost (ofCost ![1, 0, 0]) ≤ uniformModel.minCost S (a := 0) (b := 2) (by decide) ∧
    ¬ uniformModel.cost (ofCost ![1, 0, 0]) ≤
      uniformModel.cost (between S (a := 0) (b := 2) (by decide))

theorem CostModel.factorization_of_composite (S : ComposableArrows Rep n) {a b : Fin (n + 1)}
    (h : a < b) (hab : (a : ℕ) + 1 < b) (hU : M.PayloadIso (between S h.le))
    (hcopy : ∀ k ∈ steps a b, 1 ≤ M.cost (factor S k) 0)
    (δ : S.obj a ⟶ S.obj b) (hδU : M.PayloadIso δ) (hδ : M.cost δ = ![1, 0, 0]) :
    M.U.map δ = M.U.map (between S h.le) ∧
    (M.cost δ ≤ M.minCost S h ∧ M.minCost S h < ∑ k ∈ steps a b, M.cost (factor S k)) ∧
    M.cost (between S h.le) = ∑ k ∈ steps a b, M.cost (factor S k) ∧
    M.cost δ 0 + (b - a - 1) ≤ M.cost (between S h.le) 0
```

```lean
-- Buffers.lean
theorem MemoryOps.one_le_copies {Mem : Type*} (state : ∀ {a : V}, O.Carrier a → Mem)
    (content : V → Mem → Bytes)
    (hbytes : ∀ {a : V} (x : O.Carrier a), O.bytes x = content a (state x))
    (hop : ∀ {a b : V} (e : a ⟶ b), O.kind e ≠ .copy → ∀ x, state (O.act e x) = state x)
    {a b : V} (x : O.Carrier a) (hx : content b (state x) ≠ content a (state x))
    (p : Quiver.Path a b) (hp : O.model.PayloadIso (A := a) (B := b) p) :
    1 ≤ O.model.cost (A := a) (B := b) p 0

def Buffer (Cell : Type u) (l : ℕ) : Type u := Fin l ↪ Cell

inductive BufferOp : Buffer Cell l → Buffer Cell l → Type u
  | copy (a b : Buffer Cell l) : BufferOp a b
  | alloc (a : Buffer Cell l) : BufferOp a a
  | dispatch (a : Buffer Cell l) : BufferOp a a

def BufferOp.kind : ∀ {a b : Buffer Cell l}, BufferOp a b → OpKind
  | _, _, .copy _ _ => .copy
  | _, _, .alloc _ => .alloc
  | _, _, .dispatch _ => .dispatch

def Buffer.read (a : Buffer Cell l) (m : Cell → Byte) : Bytes := List.ofFn fun i => m (a.1 i)

noncomputable def BufferOp.act : ∀ {a b : Buffer Cell l}, BufferOp a b →
    (Cell → Byte) → Cell → Byte
  | _, _, .copy a b, m => fun c => if h : ∃ i, b.1 i = c then m (a.1 h.choose) else m c
  | _, _, .alloc _, m => m
  | _, _, .dispatch _, m => m

noncomputable def bufferOps (Cell : Type u) (l : ℕ) : MemoryOps (Buffer Cell l) where
  Carrier _ := Cell → Byte
  bytes {a} m := a.read m
  kind e := BufferOp.kind e
  act e := BufferOp.act e
  act_congr e m m' h := by rw [BufferOp.read_act, BufferOp.read_act, h]

def directCopy (a b : Buffer Cell l) : Quiver.Path a b := Quiver.Path.nil.cons (.copy a b)

theorem directCopy_least {a b : Buffer Cell l} (hl : 0 < l)
    (h : Disjoint (Set.range a.1) (Set.range b.1)) :
    let M := (bufferOps Cell l).model
    (∀ ψ : Quiver.Path a b, M.PayloadIso (A := a) (B := b) ψ → 1 ≤ M.cost (A := a) (B := b) ψ 0) ∧
    IsLeast {c | ∃ ψ : Quiver.Path a b, M.PayloadIso (A := a) (B := b) ψ ∧
      M.cost (A := a) (B := b) ψ = c} ![1, 0, 0]

theorem directCopy_factorization {n : ℕ} (S : ComposableArrows (Paths (Buffer Cell l)) n)
    {a b : Fin (n + 1)} (h : a < b) (hab : (a : ℕ) + 1 < b) :
    let M := (bufferOps Cell l).model
    (∀ k ∈ steps a b, 1 ≤ M.cost (factor S k) 0) →
    ∃ δ : S.obj a ⟶ S.obj b, M.PayloadIso δ ∧ M.cost δ = ![1, 0, 0] ∧
      M.U.map δ = M.U.map (between S h.le) ∧ M.cost δ ≤ M.minCost S h ∧
      M.minCost S h < M.cost (between S h.le) ∧
      M.cost δ 0 + (b - a - 1) ≤ M.cost (between S h.le) 0
```

## Corollary 4.4 (Extism elimination)

For `R(φ₂) = (1,1,1)` and `R(φ₃) ≥ (2,1,4)` the componentwise minimum is `(1,1,1)`, the chain costs at least `(3,2,5)`, and the bound in (b) holds for a direct transfer of cost `(1,0,0)` and also of cost `(1,1,1)`.

```lean
-- Factorization.lean
theorem extism {M : CostModel Rep} {TC TGo TWasm : Rep} (φ₂ : TC ⟶ TGo) (φ₃ : TGo ⟶ TWasm)
    (h₂ : M.PayloadIso φ₂) (h₃ : M.PayloadIso φ₃) (c₂ : M.cost φ₂ = ![1, 1, 1])
    (c₃ : ![2, 1, 4] ≤ M.cost φ₃) :
    M.cost φ₂ ⊓ M.cost φ₃ = ![1, 1, 1] ∧ ![3, 2, 5] ≤ M.cost (φ₂ ≫ φ₃) ∧
    ∀ δ : TC ⟶ TWasm, M.PayloadIso δ → M.cost δ ≤ ![1, 1, 1] →
      M.U.map δ = M.U.map (φ₂ ≫ φ₃) ∧
      M.cost δ ≤ M.cost φ₂ ⊓ M.cost φ₃ ∧ M.cost φ₂ ⊓ M.cost φ₃ < M.cost φ₂ + M.cost φ₃ ∧
      M.cost δ 0 + 1 ≤ M.cost (φ₂ ≫ φ₃) 0
```

## Corollary 4.5 (Decomposition)

Every chain partitions into the factors with `U(φ_k) ≠ id` and maximal runs of consecutive payload isomorphisms. The factorization keeps the former, keeps runs of length one, and collapses each longer run that satisfies its hypotheses to a single direct morphism.

```lean
-- Decomposition.lean
structure IsMaximalRun (p : Fin n → Prop) (a b : Fin (n + 1)) : Prop where
  lt : a < b
  all : ∀ k ∈ steps a b, p k
  left : ∀ k : Fin n, k.succ = a → ¬ p k
  right : ∀ k : Fin n, k.castSucc = b → ¬ p k

structure IsPartition (p : Fin n → Prop) {m : ℕ} (c : Fin (m + 1) → Fin (n + 1)) : Prop where
  strictMono : StrictMono c
  zero : c 0 = 0
  last : c (Fin.last m) = Fin.last n
  piece : ∀ i : Fin m,
    (∃ k : Fin n, c i.castSucc = k.castSucc ∧ c i.succ = k.succ ∧ ¬ p k) ∨
      IsMaximalRun p (c i.castSucc) (c i.succ)

def IsCut (p : Fin n → Prop) (x : Fin (n + 1)) : Prop :=
  ∀ k k' : Fin n, k.succ = x → k'.castSucc = x → ¬ (p k ∧ p k')

theorem exists_partition (p : Fin n → Prop) :
    ∃ (m : ℕ) (c : Fin (m + 1) → Fin (n + 1)), IsPartition p c

theorem existsUnique_piece {m : ℕ} {c : Fin (m + 1) → Fin (n + 1)} (hc : StrictMono c)
    (h0 : c 0 = 0) (hl : c (Fin.last m) = Fin.last n) (k : Fin n) :
    ∃! i : Fin m, k ∈ steps (c i.castSucc) (c i.succ)

theorem IsPartition.range_eq {p : Fin n → Prop} {m : ℕ} {c : Fin (m + 1) → Fin (n + 1)}
    (h : IsPartition p c) : Set.range c = {x | IsCut p x}

abbrev total {Rep : Type u} [Category.{v} Rep] (S : ComposableArrows Rep n) :
    S.obj 0 ⟶ S.obj (Fin.last n) := between S (Fin.zero_le _)

def CostModel.Collapsible (S : ComposableArrows Rep n) (a b : Fin (n + 1)) : Prop :=
  (a : ℕ) + 1 < b ∧ M.IsRun S a b ∧ (∀ k ∈ steps a b, 1 ≤ M.cost (factor S k) 0) ∧
    ∃ δ : S.obj a ⟶ S.obj b, M.PayloadIso δ ∧ M.cost δ = ![1, 0, 0]

noncomputable def CostModel.replacement (S : ComposableArrows Rep n) {a b : Fin (n + 1)}
    (h : a ≤ b) : S.obj a ⟶ S.obj b :=
  if hc : M.Collapsible S a b then hc.2.2.2.choose else between S h

noncomputable def CostModel.collapse (S : ComposableArrows Rep n) {m : ℕ}
    {c : Fin (m + 1) → Fin (n + 1)} (hc : Monotone c) : ComposableArrows Rep m :=
  ComposableArrows.mkOfObjOfMapSucc (fun i => S.obj (c i))
    fun i => M.replacement S (hc i.castSucc_lt_succ.le)

theorem CostModel.collapse_factor (S : ComposableArrows Rep n) {m : ℕ}
    {c : Fin (m + 1) → Fin (n + 1)}
    (hp : IsPartition (fun k => M.PayloadIso (factor S k)) c) (i : Fin m) :
    let hc := hp.strictMono.monotone
    let h := hc i.castSucc_lt_succ.le
    ((∃ k : Fin n, c i.castSucc = k.castSucc ∧ c i.succ = k.succ ∧ ¬ M.PayloadIso (factor S k)) →
      factor (M.collapse S hc) i = between S h) ∧
    ((c i.succ : ℕ) = c i.castSucc + 1 → factor (M.collapse S hc) i = between S h) ∧
    (¬ M.Collapsible S (c i.castSucc) (c i.succ) → factor (M.collapse S hc) i = between S h) ∧
    (M.Collapsible S (c i.castSucc) (c i.succ) →
      M.PayloadIso (factor (M.collapse S hc) i) ∧
        M.cost (factor (M.collapse S hc) i) = ![1, 0, 0])

theorem CostModel.collapse_total (S : ComposableArrows Rep n) {m : ℕ}
    {c : Fin (m + 1) → Fin (n + 1)}
    (hp : IsPartition (fun k => M.PayloadIso (factor S k)) c) :
    let T := M.collapse S hp.strictMono.monotone
    HEq (M.U.map (total T)) (M.U.map (total S)) ∧
    M.cost (total T) ≤ M.cost (total S) ∧
    (M.cost (total T) 0 + ∑ i with M.Collapsible S (c (Fin.castSucc i)) (c i.succ),
      ((c i.succ : ℕ) - c i.castSucc - 1) ≤ M.cost (total S) 0) ∧
    ((∃ i : Fin m, M.Collapsible S (c i.castSucc) (c i.succ)) →
      M.cost (total T) < M.cost (total S))
```

## Definition 5.1 (Disjoint address-space separation)

Memory is a set of cells that hold one byte each, and a byte-write changes one cell. `H` and `W` are disjoint, and guest code reads and writes only cells of `W`. A round-trip call takes its input from a buffer in `W` and leaves its result in a buffer in `H`; both are fixed in advance, and what the host does before the guest runs does not depend on the result. This last condition is the order of the quantifiers in `two_memcpys` below. The call is a first phase of the host and then one or more rounds, in which the guest runs and the host acts.

```lean
-- Memory.lean
def run (m : Cell → B) (ws : List (Cell × B)) : Cell → B :=
  ws.foldl (fun m w => Function.update m w.1 w.2) m

structure Memcpy (Cell : Type*) where
  /-- the number of bytes -/
  len : ℕ
  /-- the cells read -/
  src : Fin len → Cell
  /-- the cells written -/
  dst : Fin len ↪ Cell

inductive HostOp (Cell B : Type*)
  | store (c : Cell) (b : B)
  | memcpy (c : Memcpy Cell)

def HostOp.IsMemcpy : HostOp Cell B → Bool
  | store _ _ => false
  | memcpy _ => true

def HostOp.writes (m : Cell → B) : HostOp Cell B → List (Cell × B)
  | store c b => [(c, b)]
  | memcpy c => List.ofFn fun i => (c.dst i, m (c.src i))

def HostOp.writesList [DecidableEq Cell] (m : Cell → B) : List (HostOp Cell B) → List (Cell × B)
  | [] => []
  | op :: ops => op.writes m ++ writesList (run m (op.writes m)) ops

def Guest (W : Set Cell) (B : Type*) := (W → B) → List (W × B)

def Guest.writes {W : Set Cell} (g : Guest W B) (m : Cell → B) : List (Cell × B) :=
  (g fun c => m c).map fun w => ((w.1 : Cell), w.2)

structure Separated (H W : Set Cell) {n k : ℕ} (inBuf : Fin n → Cell) (outBuf : Fin k → Cell) :
    Prop where
  disjoint : Disjoint H W
  in_mem : ∀ i, inBuf i ∈ W
  in_inj : Function.Injective inBuf
  out_mem : ∀ i, outBuf i ∈ H
  out_inj : Function.Injective outBuf

def roundWrites {W : Set Cell} (m : Cell → B) :
    List (Guest W B × List (HostOp Cell B)) → List (Cell × B)
  | [] => []
  | (g, ops) :: rs =>
    let ws := g.writes m ++ HostOp.writesList (run m (g.writes m)) ops
    ws ++ roundWrites (run m ws) rs

structure RoundTrip (W : Set Cell) (inBuf : Fin n → Cell) (outBuf : Fin k → Cell) (m₀ : Cell → B)
    (x : Fin n → B) (y : Fin k → B) where
  /-- what the host does before the guest starts -/
  before : List (HostOp Cell B)
  /-- the runs of the guest, each with what the host does after it -/
  rounds : List (Guest W B × List (HostOp Cell B))
  guest_runs : rounds ≠ []
  input_ready : ∀ i, run m₀ (HostOp.writesList m₀ before) (inBuf i) = x i
  output_ready : ∀ i,
    let m₁ := run m₀ (HostOp.writesList m₀ before)
    run m₁ (roundWrites m₁ rounds) (outBuf i) = y i

def RoundTrip.mem₁ : Cell → B := run m₀ (HostOp.writesList m₀ r.before)

def RoundTrip.trace : List (Cell × B) :=
  HostOp.writesList m₀ r.before ++ roundWrites r.mem₁ r.rounds

def RoundTrip.writes : ℕ := r.trace.length

def RoundTrip.after : List (HostOp Cell B) := r.rounds.flatMap Prod.snd

def RoundTrip.memcpys : ℕ := (r.before ++ r.after).countP HostOp.IsMemcpy
```

## Theorem 5.2 (Irreducibility of the two-write minimum)

For any initial contents of memory there are an `n`-byte input and an `m`-byte result for which every round-trip call performs at least `n + m` byte-writes. For `n, m > 0`, a host that changes memory only by `memcpy` needs at least two `memcpy` operations for some input and some result, and two suffice if the input lies in `H` and the guest leaves the result in `W`. The paper's `m` is `k` in Lean.

```lean
-- Memory.lean
theorem writes_lower_bound [Nontrivial B] (sep : Separated H W inBuf outBuf) (m₀ : Cell → B) :
    ∃ (x : Fin n → B) (y : Fin k → B), ∀ m : Cell → B, (∀ i, m (inBuf i) = m₀ (inBuf i)) →
      (∀ i, m (outBuf i) = m₀ (outBuf i)) →
      ∀ r : RoundTrip W inBuf outBuf m x y, n + k ≤ r.writes

theorem two_memcpys [Nontrivial B] (sep : Separated H W inBuf outBuf) (hn : 0 < n) (hk : 0 < k)
    (m₀ : Cell → B) :
    ∃ x : Fin n → B, ∀ m : Cell → B, (∀ i, m (inBuf i) = m₀ (inBuf i)) →
      ∀ before : List (HostOp Cell B), (∀ op ∈ before, op.IsMemcpy) →
      ∃ y : Fin k → B, ∀ r : RoundTrip W inBuf outBuf m x y, r.before = before →
        (∀ op ∈ r.after, op.IsMemcpy) → 1 ≤ r.before.countP HostOp.IsMemcpy ∧
          1 ≤ r.after.countP HostOp.IsMemcpy ∧ 2 ≤ r.memcpys

theorem two_memcpys_suffice (sep : Separated H W inBuf outBuf) (m₀ : Cell → B) (x : Fin n → B)
    (y : Fin k → B) (src : Fin n → Cell) (hsrc : ∀ i, m₀ (src i) = x i) (res : Fin k → Cell)
    (g : Guest W B)
    (hg : ∀ m : Cell → B, (∀ i, m (inBuf i) = x i) → (∀ c ∉ Set.range inBuf, m c = m₀ c) →
      ∀ i, run m (g.writes m) (res i) = y i) :
    ∃ r : RoundTrip W inBuf outBuf m₀ x y,
      r.before = [.memcpy ⟨n, src, ⟨inBuf, sep.in_inj⟩⟩] ∧
      r.rounds = [(g, [.memcpy ⟨k, res, ⟨outBuf, sep.out_inj⟩⟩])] ∧
      r.memcpys = 2 ∧ r.writes = n + k + (g.writes r.mem₁).length

theorem exists_two_memcpys (sep : Separated H W inBuf outBuf) (m₀ : Cell → B) (x : Fin n → B)
    (src : Fin n → Cell) (hsrc : ∀ i, m₀ (src i) = x i) (res : Fin k ↪ W) :
    ∃ before : List (HostOp Cell B), (∀ op ∈ before, op.IsMemcpy) ∧
      ∀ y : Fin k → B, ∃ r : RoundTrip W inBuf outBuf m₀ x y, r.before = before ∧
        (∀ op ∈ r.after, op.IsMemcpy) ∧ r.memcpys = 2

theorem echo_writes {outBuf : Fin n → Cell} (sep : Separated H W inBuf outBuf) (m₀ : Cell → B)
    (x : Fin n → B) (src : Fin n → Cell) (hsrc : ∀ i, m₀ (src i) = x i) :
    ∃ r : RoundTrip W inBuf outBuf m₀ x x, r.memcpys = 2 ∧ r.writes = n + n
```

## What Theorem 5.2 needs

The bound on byte-writes holds without disjoint regions. The bound of two `memcpy`s needs disjoint regions, a host that writes only by `memcpy`, and a result that is not known before the call.

```lean
-- Memory.lean
theorem writes_lower_bound_of_injective [Nontrivial B] {inBuf : Fin n → Cell}
    {outBuf : Fin k → Cell} (hin : Function.Injective inBuf) (hout : Function.Injective outBuf)
    (m₀ : Cell → B) :
    ∃ (x : Fin n → B) (y : Fin k → B), ∀ m : Cell → B, (∀ i, m (inBuf i) = m₀ (inBuf i)) →
      (∀ i, m (outBuf i) = m₀ (outBuf i)) →
      ∀ r : RoundTrip W inBuf outBuf m x y, n + k ≤ r.writes

theorem one_memcpy_with_store (sep : Separated H W inBuf outBuf) (m₀ : Cell → B) (x : Fin n → B)
    (y : Fin k → B) (res : Fin k ↪ W) :
    ∃ r : RoundTrip W inBuf outBuf m₀ x y, r.memcpys = 1 ∧ r.writes = n + k + k

theorem one_memcpy_of_known_result :
    ∃ (m₀ : Fin 131074 → Byte) (inBuf outBuf : Fin 1 → Fin 131074),
      Separated {c | c ≠ 131073} {131073} inBuf outBuf ∧ ∀ x y : Fin 1 → Byte,
        ∃ (r : RoundTrip {131073} inBuf outBuf m₀ x y) (c : Memcpy (Fin 131074)) (s d : ℕ),
          r.before = [.memcpy c] ∧ r.after = [] ∧ r.memcpys = 1 ∧
            ∀ i, (c.src i : ℕ) = s + i ∧ (c.dst i : ℕ) = d + i

theorem one_memcpy_of_overlap (hin : Function.Injective inBuf) (hout : Function.Injective outBuf)
    (hW : ∀ i, outBuf i ∈ W) (m₀ : Cell → B) (x : Fin n → B) (src : Fin n → Cell)
    (hsrc : ∀ i, m₀ (src i) = x i) :
    ∃ before : List (HostOp Cell B), (∀ op ∈ before, op.IsMemcpy) ∧
      ∀ y : Fin k → B, ∃ r : RoundTrip W inBuf outBuf m₀ x y, r.before = before ∧ r.after = [] ∧
        r.memcpys = 1
```

## The average bound after Theorem 5.2

For uniformly random input and result the expected number of byte-writes is at least `255/256 (n + m)`.

```lean
-- Memory.lean
theorem RoundTrip.card_add_card_le [DecidableEq B] (sep : Separated H W inBuf outBuf) :
    (Finset.univ.filter fun i => x i ≠ m₀ (inBuf i)).card +
      (Finset.univ.filter fun i => y i ≠ m₀ (outBuf i)).card ≤ r.writes

theorem expected_writes [Fintype B] [Nonempty B] (sep : Separated H W inBuf outBuf)
    (a : Fin n → B) (b : Fin k → B) (m : (Fin n → B) → (Fin k → B) → Cell → B)
    (hm : ∀ x y i, m x y (inBuf i) = a i) (hm' : ∀ x y i, m x y (outBuf i) = b i)
    (r : ∀ x y, RoundTrip W inBuf outBuf (m x y) x y) :
    (1 - 1 / (Fintype.card B : ℝ)) * (n + k) ≤
      (∑ x, ∑ y, ((r x y).writes : ℝ)) / (Fintype.card ((Fin n → B) × (Fin k → B)) : ℝ)

theorem expected_writes_byte (sep : Separated H W inBuf outBuf)
    (a : Fin n → Byte) (b : Fin k → Byte) (m : (Fin n → Byte) → (Fin k → Byte) → Cell → Byte)
    (hm : ∀ x y i, m x y (inBuf i) = a i) (hm' : ∀ x y i, m x y (outBuf i) = b i)
    (r : ∀ x y, RoundTrip W inBuf outBuf (m x y) x y) :
    (255 / 256 : ℝ) * (n + k) ≤
      (∑ x, ∑ y, ((r x y).writes : ℝ)) /
        (Fintype.card ((Fin n → Byte) × (Fin k → Byte)) : ℝ)
```

## Definition 7.1 (Arrow classes)

Only the word "lossy" is formalized: a compiler is lossy if it sends two programs that behave differently to the same program.

```lean
-- Routes.lean
def Lossy {A B X : Type*} (beh : A → X) (c : A → B) : Prop := ∃ p q, beh p ≠ beh q ∧ c p = c q

structure Programs {Env : Type u} (P : Runtimes.{v₁, v₂} Env) where
  /-- the programs of an environment -/
  Prog : Env → Type w
  /-- the possible behaviours of its programs -/
  Behaviour : Env → Type w
  /-- the behaviour of a program -/
  beh : ∀ {A : Env}, Prog A → Behaviour A
  /-- a compiler sends a program of `A` to a program of `B` -/
  actC : ∀ {A B : Env}, P.compile.Hom A B → Prog A → Prog B
  /-- a host arrow sends a guest to the host program that runs it. Here it goes from the guest to
  the host; the paper draws it from the host to the guest -/
  actH : ∀ {A B : Env}, P.host.Hom A B → Prog A → Prog B
  actC_id : ∀ A, actC (P.compile.id A) = id
  actC_comp : ∀ {A B C : Env} (f : P.compile.Hom A B) (g : P.compile.Hom B C),
    actC (P.compile.comp f g) = actC g ∘ actC f
```

## Proposition 7.2 (Non-invertibility)

A lossy compile-class arrow `c : A ⇒ B` has no left inverse. In particular no host-class arrow `h : A → B` satisfies `h ∘ c = id` on programs. The paper draws `h` from the host to the guest, so on programs it goes from `B` to `A`; the first part of `non_invertibility` covers it. The proposition says nothing about `c ∘ h`.

```lean
-- Routes.lean
theorem Lossy.not_leftInverse {A B X : Type*} {beh : A → X} {c : A → B} (h : Lossy beh c)
    (g : B → A) : g ∘ c ≠ id

theorem non_invertibility {Env : Type u} {P : Runtimes.{v₁, v₂} Env} (𝒜 : Programs.{w} P)
    {A B : Env} (c : P.compile.Hom A B) (hc : Lossy 𝒜.beh (𝒜.actC c)) :
    (∀ g : 𝒜.Prog B → 𝒜.Prog A, g ∘ 𝒜.actC c ≠ id) ∧
    (∀ c' : P.compile.Hom B A, P.compile.comp c c' ≠ P.compile.id A) ∧
    (∀ h : P.host.Hom B A, 𝒜.actH h ∘ 𝒜.actC c ≠ id)

theorem lossy_example : Lossy (id : Byte × Byte → Byte × Byte) Prod.fst ∧
    ∃ h : Byte → Byte × Byte, Prod.fst ∘ h = id
```

## Definition 7.3 (The polyglot runtime double category)

Objects are runtime environments, horizontal arrows are compile-class, vertical arrows are host-class, and both classes carry composable payload maps. There is one square with sides `f, f', v, v'` if `U(v') ∘ U(f) = U(f') ∘ U(v)`, and none otherwise. The general notion of a strict double category is defined first.

```lean
-- DoubleCategory.lean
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

theorem Runtimes.nonempty_sq_iff {A B C D : Env} (f : P.compile.Hom A B) (f' : P.compile.Hom C D)
    (v : P.host.Hom A C) (v' : P.host.Hom B D) :
    Nonempty (P.double.Sq f f' v v') ↔ P.payC f ≫ P.payH v' = P.payH v ≫ P.payC f'
```

## Remark 7.5 (Relation to the factorization theorem)

The factorization theorem produces squares with identity horizontal sides. Each payload class contains morphisms of minimal cost, and there may be several with incomparable costs.

```lean
-- Routes.lean
structure Runtimes.Costs where
  /-- the cost of a compile-class arrow -/
  costC : ∀ {A B : Env}, P.compile.Hom A B → Cost
  /-- the cost of a host-class arrow -/
  costH : ∀ {A B : Env}, P.host.Hom A B → Cost
  costC_id : ∀ A, costC (P.compile.id A) = 0
  costC_comp : ∀ {A B C : Env} (f : P.compile.Hom A B) (g : P.compile.Hom B C),
    costC (P.compile.comp f g) = costC f + costC g
  costH_id : ∀ A, costH (P.host.id A) = 0
  costH_comp : ∀ {A B C : Env} (f : P.host.Hom A B) (g : P.host.Hom B C),
    costH (P.host.comp f g) = costH f + costH g

def Runtimes.Costs.hostModel : @CostModel Env P.host :=
  letI := P.host
  { U := { obj := P.contents, map := P.payH, map_id := P.payH_id, map_comp := P.payH_comp }
    cost := K.costH
    cost_id := K.costH_id
    cost_comp := K.costH_comp }

theorem Runtimes.nonempty_sq_id_iff {A C : Env} (v w : P.host.Hom A C) :
    Nonempty (P.double.Sq (P.compile.id A) (P.compile.id C) v w) ↔ P.payH v = P.payH w

theorem Runtimes.factorization_square :
    let _ : Category Env := P.host
    ∀ {n : ℕ} (S : ComposableArrows Env n) {a b : Fin (n + 1)} (h : a < b)
      (_ : (a : ℕ) + 1 < b) (_ : K.hostModel.IsRun S a b)
      (_ : ∀ k ∈ steps a b, 1 ≤ K.costH (factor S k) 0)
      (δ : S.obj a ⟶ S.obj b) (_ : K.hostModel.PayloadIso δ) (_ : K.costH δ = ![1, 0, 0]),
      Nonempty (P.double.Sq (P.compile.id _) (P.compile.id _) δ (between S h.le)) ∧
        K.costH δ < K.costH (between S h.le)

theorem CostModel.exists_minimal_cost {Rep : Type u} [Category.{v} Rep] (M : CostModel Rep)
    {A B : Rep} (φ : A ⟶ B) : ∃ ψ : A ⟶ B, M.U.map ψ = M.U.map φ ∧ M.cost ψ ≤ M.cost φ ∧
      ∀ χ : A ⟶ B, M.U.map χ = M.U.map φ → ¬ M.cost χ < M.cost ψ

theorem minimal_costs_incomparable : ∃ (M : CostModel Limits.WalkingParallelPair)
    (φ ψ : Limits.WalkingParallelPair.zero ⟶ Limits.WalkingParallelPair.one),
    M.U.map φ = M.U.map ψ ∧ ¬ M.cost φ ≤ M.cost ψ ∧ ¬ M.cost ψ ≤ M.cost φ ∧
      ∀ χ : Limits.WalkingParallelPair.zero ⟶ Limits.WalkingParallelPair.one,
        ¬ M.cost χ < M.cost φ ∧ ¬ M.cost χ < M.cost ψ
```

## Section 7.3 (The PHP-Go-Wasm triangle)

The triangle commutes on `U` and not on `R`. It is a square of `𝒫` whose horizontal sides are identities.

```lean
-- Triangle.lean
inductive Env
  | php | go | rust | wasm

inductive CompileStep : Env → Env → Type
  | goWasm : CompileStep .go .wasm
  | rustWasm : CompileStep .rust .wasm

inductive HostStep : Env → Env → Type
  | cgo : HostStep .php .go
  | wazero : HostStep .go .wasm
  | wasmtime : HostStep .php .wasm

def HostStep.cost : ∀ {A B : Env}, HostStep A B → Cost
  | _, _, .cgo => ![1, 1, 1]
  | _, _, .wazero => ![1, 0, 1]
  | _, _, .wasmtime => ![1, 0, 1]

def triangle : Runtimes Env where
  compile := @Paths.categoryPaths Env compileQuiver
  host := @Paths.categoryPaths Env hostQuiver
  contents _ := allBytes
  payC _ := 𝟙 _
  payH _ := 𝟙 _
  payC_id _ := rfl
  payC_comp _ _ := rfl
  payH_id _ := rfl
  payH_comp _ _ := rfl

def triangleCosts : triangle.Costs where
  costC _ := 0
  costH {A B} p := @pathCost Env hostQuiver HostStep.cost A B p
  costC_id _ := rfl
  costC_comp _ _ := rfl
  costH_id A := @pathCost_nil Env hostQuiver HostStep.cost A
  costH_comp f g := @pathCost_comp Env hostQuiver HostStep.cost _ _ f _ g

def hostArrow {A B : Env} (e : HostStep A B) : triangle.host.Hom A B :=
  @Quiver.Hom.toPath Env hostQuiver A B e

def viaGo : triangle.host.Hom .php .wasm :=
  triangle.host.comp (hostArrow .cgo) (hostArrow .wazero)

def direct : triangle.host.Hom .php .wasm := hostArrow .wasmtime

theorem triangle_commutes :
    Nonempty (triangle.double.Sq (triangle.compile.id .php) (triangle.compile.id .wasm)
      viaGo direct) ∧ triangleCosts.costH direct < triangleCosts.costH viaGo
```

## Remark 7.7 (Cost enrichment of the double category)

The least cost over all paths between two objects is a Lawvere metric in each component, and the squares relate paths of different cost.

```lean
-- Routes.lean
def Runtimes.Routes (_ : Runtimes.{v₁, v₂} Env) : Type u := Env

def Runtimes.stepC {A B : Env} (f : P.compile.Hom A B) : @Quiver.Hom P.Routes _ A B := Sum.inl f

def Runtimes.stepH {A B : Env} (v : P.host.Hom A B) : @Quiver.Hom P.Routes _ A B := Sum.inr v

def Runtimes.Costs.routesModel : CostModel (Paths P.Routes) :=
  pathModel (V := P.Routes) (fun e => Sum.elim K.costC K.costH e)
    { obj := P.contents, map := fun e => Sum.elim P.payC P.payH e }

noncomputable def Runtimes.Costs.dist (A B : Env) : Fin 3 → ℕ∞ :=
  K.routesModel.d (Rep := Paths P.Routes) A B

theorem Runtimes.routes_metric :
    (∀ A : Env, K.dist A A = 0) ∧
    (∀ A B C : Env, K.dist A C ≤ K.dist A B + K.dist B C) ∧
    (∀ {A B : Env} (f : P.compile.Hom A B) (i : Fin 3), K.dist A B i ≤ K.costC f i) ∧
    (∀ {A B : Env} (v : P.host.Hom A B) (i : Fin 3), K.dist A B i ≤ K.costH v i)

theorem Runtimes.nonempty_sq_iff_routes {A B C D : Env} (f : P.compile.Hom A B)
    (f' : P.compile.Hom C D) (v : P.host.Hom A C) (v' : P.host.Hom B D) :
    let p : Quiver.Path (V := P.Routes) A D := (Quiver.Path.nil.cons (stepC f)).cons (stepH v')
    let q : Quiver.Path (V := P.Routes) A D := (Quiver.Path.nil.cons (stepH v)).cons (stepC f')
    (Nonempty (P.double.Sq f f' v v') ↔ K.routesModel.U.map p = K.routesModel.U.map q) ∧
      K.routesModel.cost p = K.costC f + K.costH v' ∧
      K.routesModel.cost q = K.costH v + K.costC f'
```

## Proposition 7.8(a) (Strictness)

`𝒫` is a strict double category, with at most one square on any boundary. The first part is the definition `Runtimes.double` above, whose fields prove the laws.

```lean
-- DoubleCategory.lean
theorem Runtimes.subsingleton_sq {A B C D : Env} (f : P.compile.Hom A B) (f' : P.compile.Hom C D)
    (v : P.host.Hom A C) (v' : P.host.Hom B D) : Subsingleton (P.double.Sq f f' v v')
```

## Proposition 7.8(b) (Companions and conjoints)

A host-class arrow `v : A → C` has a companion if and only if some compile-class arrow `A ⇒ C` has payload map `U(v)`. It has a conjoint if and only if `U(v)` is a bijection and some compile-class arrow `C ⇒ A` has payload map `U(v)⁻¹`.

```lean
-- DoubleCategory.lean
structure StrictDouble.Companion {A C : Obj} (v : 𝔻.V.Hom A C) where
  /-- the horizontal arrow -/
  f : 𝔻.H.Hom A C
  /-- the first square -/
  α : 𝔻.Sq f (𝔻.H.id C) v (𝔻.V.id C)
  /-- the second square -/
  β : 𝔻.Sq (𝔻.H.id A) f (𝔻.V.id A) v
  horizontal : HEq (𝔻.hComp β α) (𝔻.vId f)
  vertical : HEq (𝔻.vComp β α) (𝔻.hId v)

structure StrictDouble.Conjoint {A C : Obj} (v : 𝔻.V.Hom A C) where
  /-- the horizontal arrow -/
  g : 𝔻.H.Hom C A
  /-- the first square -/
  α : 𝔻.Sq g (𝔻.H.id C) (𝔻.V.id C) v
  /-- the second square -/
  β : 𝔻.Sq (𝔻.H.id A) g v (𝔻.V.id A)
  horizontal : HEq (𝔻.hComp α β) (𝔻.vId g)
  vertical : HEq (𝔻.vComp β α) (𝔻.hId v)

theorem Runtimes.nonempty_companion_iff {A C : Env} (v : P.host.Hom A C) :
    Nonempty (P.double.Companion v) ↔ ∃ f : P.compile.Hom A C, P.payC f = P.payH v

theorem Runtimes.nonempty_conjoint_iff {A C : Env} (v : P.host.Hom A C) :
    Nonempty (P.double.Conjoint v) ↔ ∃ hb : Function.Bijective (P.payH v),
      ∃ g : P.compile.Hom C A, P.payC g = (Equiv.ofBijective _ hb).symm
```

## Proposition 7.8(c) (Fibrancy)

`𝒫` is fibrant if and only if both conditions in (b) hold for every host-class arrow.

```lean
-- DoubleCategory.lean
def StrictDouble.IsCartesian {A B C D : Obj} {N : 𝔻.H.Hom A B} {M : 𝔻.H.Hom C D} {f : 𝔻.V.Hom A C}
    {g : 𝔻.V.Hom B D} (α : 𝔻.Sq N M f g) : Prop :=
  ∀ {A' B' : Obj} (h : 𝔻.V.Hom A' A) (k : 𝔻.V.Hom B' B) (N' : 𝔻.H.Hom A' B')
    (β : 𝔻.Sq N' M (𝔻.V.comp h f) (𝔻.V.comp k g)), ∃! γ : 𝔻.Sq N' N h k, 𝔻.vComp γ α = β

def StrictDouble.Fibrant : Prop :=
  ∀ {A B C D : Obj} (f : 𝔻.V.Hom A C) (M : 𝔻.H.Hom C D) (g : 𝔻.V.Hom B D),
    ∃ (N : 𝔻.H.Hom A B) (α : 𝔻.Sq N M f g), IsCartesian α

theorem Runtimes.fibrant_iff_companion_conjoint : P.double.Fibrant ↔
    ∀ {A C : Env} (v : P.host.Hom A C),
      Nonempty (P.double.Companion v) ∧ Nonempty (P.double.Conjoint v)

theorem Runtimes.fibrant_iff : P.double.Fibrant ↔ ∀ {A C : Env} (v : P.host.Hom A C),
    (∃ f : P.compile.Hom A C, P.payC f = P.payH v) ∧
      ∃ hb : Function.Bijective (P.payH v),
        ∃ g : P.compile.Hom C A, P.payC g = (Equiv.ofBijective _ hb).symm

theorem Runtimes.bijective_of_fibrant (h : P.double.Fibrant) {A C : Env} (v : P.host.Hom A C) :
    Function.Bijective (P.payH v)
```

## Text after Proposition 7.8

With the compile-class arrows of Definition 7.1 no nonidentity one leaves Wasm, so the host-class arrow from Go to Wasm has no conjoint and `𝒫` is not fibrant. The last theorem is an instance that is fibrant.

```lean
-- DoubleCategory.lean
theorem Runtimes.isEmpty_conjoint {A C : Env} (v : P.host.Hom A C)
    (h : IsEmpty (P.compile.Hom C A)) : IsEmpty (P.double.Conjoint v)

theorem Runtimes.isEmpty_companion {A C : Env} (v : P.host.Hom A C)
    (h : IsEmpty (P.compile.Hom A C)) : IsEmpty (P.double.Companion v)

theorem Runtimes.not_fibrant {A C : Env} (v : P.host.Hom A C)
    (h : IsEmpty (P.compile.Hom C A) ∨ IsEmpty (P.compile.Hom A C)) : ¬ P.double.Fibrant
```

```lean
-- Triangle.lean
theorem compile_from_wasm {A : Env} (p : triangle.compile.Hom .wasm A) :
    (⟨A, p⟩ : Σ A, triangle.compile.Hom .wasm A) = ⟨.wasm, triangle.compile.id .wasm⟩

theorem wazero_isEmpty_conjoint : IsEmpty (triangle.double.Conjoint (hostArrow .wazero))

theorem triangle_not_fibrant : ¬ triangle.double.Fibrant

def mutualRuntimes (Env : Type) : Runtimes Env where
  compile := oneArrow Env
  host := oneArrow Env
  contents _ := allBytes
  payC _ := 𝟙 _
  payH _ := 𝟙 _
  payC_id _ := rfl
  payC_comp _ _ := rfl
  payH_id _ := rfl
  payH_comp _ _ := rfl

theorem mutualRuntimes_fibrant (Env : Type) : (mutualRuntimes Env).double.Fibrant
```

## Remark 7.4 (Why double category, not bicategory), the two bicategories

The compile-class arrows with the squares between identity host-class arrows form a bicategory `P.Hor`, and the host-class arrows with the squares between identity compile-class arrows form a bicategory `P.Ver`. In both there is a 2-cell between two arrows exactly when their payload maps are equal.

```lean
-- Equipment.lean
theorem Runtimes.nonempty_hCell_iff {A B : Env} (f g : P.compile.Hom A B) :
    Nonempty (P.double.Sq f g (P.host.id A) (P.host.id B)) ↔ P.payC f = P.payC g

theorem Runtimes.nonempty_vCell_iff {A B : Env} (v w : P.host.Hom A B) :
    Nonempty (P.double.Sq (P.compile.id A) (P.compile.id B) v w) ↔ P.payH v = P.payH w

structure Runtimes.Hor (P : Runtimes.{v₁, v₂} Env) where
  /-- the runtime environment -/
  env : Env

instance Runtimes.horCat (A B : P.Hor) : Category.{0} (A ⟶ B) where
  Hom f g := P.double.Sq f g (P.host.id A.env) (P.host.id B.env)
  id f := P.double.vId f
  comp α β := P.hCell ((payC_of_hCell α).trans (payC_of_hCell β))
  id_comp _ := (P.subsingleton_sq _ _ _ _).elim _ _
  comp_id _ := (P.subsingleton_sq _ _ _ _).elim _ _
  assoc _ _ _ := (P.subsingleton_sq _ _ _ _).elim _ _

def Runtimes.horPay {A B : P.Hor} (f : A ⟶ B) : P.contents A.env ⟶ P.contents B.env := P.payC f

instance Runtimes.horBicategory : Bicategory.{0, v₁} P.Hor :=
  thinBicategory P.horCat P.subsingleton_hor
    (fun f _ _ α => P.horCell (by rw [P.horPay_comp, P.horPay_comp, horPay_of_cell α]))
    (fun α h => P.horCell (by rw [P.horPay_comp, P.horPay_comp, horPay_of_cell α]))
    (fun _ _ _ => P.horIso (by simp only [P.horPay_comp, Category.assoc]))
    (fun _ => P.horIso (by rw [P.horPay_comp, P.horPay_id, Category.id_comp]))
    (fun _ => P.horIso (by rw [P.horPay_comp, P.horPay_id, Category.comp_id]))

structure Runtimes.Ver (P : Runtimes.{v₁, v₂} Env) where
  /-- the runtime environment -/
  env : Env

instance Runtimes.verCat (A B : P.Ver) : Category.{0} (A ⟶ B) where
  Hom f g := P.double.Sq (P.compile.id A.env) (P.compile.id B.env) f g
  id f := P.double.hId f
  comp α β := P.vCell ((payH_of_vCell α).trans (payH_of_vCell β))
  id_comp _ := (P.subsingleton_sq _ _ _ _).elim _ _
  comp_id _ := (P.subsingleton_sq _ _ _ _).elim _ _
  assoc _ _ _ := (P.subsingleton_sq _ _ _ _).elim _ _

instance Runtimes.verBicategory : Bicategory.{0, v₂} P.Ver :=
  thinBicategory P.verCat P.subsingleton_ver
    (fun f _ _ α => P.verCell (by rw [P.verPay_comp, P.verPay_comp, verPay_of_cell α]))
    (fun α h => P.verCell (by rw [P.verPay_comp, P.verPay_comp, verPay_of_cell α]))
    (fun _ _ _ => P.verIso (by simp only [P.verPay_comp, Category.assoc]))
    (fun _ => P.verIso (by rw [P.verPay_comp, P.verPay_id, Category.id_comp]))
    (fun _ => P.verIso (by rw [P.verPay_comp, P.verPay_id, Category.comp_id]))
```

## Remark 7.4, the last two sentences

When `𝒫` is fibrant, the bicategorical and the double-categorical formulations are interchangeable. In Lean, for `𝒫`: the companions are a pseudofunctor from `P.Ver` to `P.Hor`, the identity on objects and bijective on 2-cells. `𝒫` is fibrant exactly when every host-class arrow has a companion with a right adjoint. The squares of `𝒫` with sides `f, f', v, v'` are the 2-cells from `f ≫ v'_*` to `v_* ≫ f'`.

```lean
-- Equipment.lean
theorem Runtimes.payC_companion {A C : Env} {v : P.host.Hom A C} (c : P.double.Companion v) :
    P.payC c.f = P.payH v

def Runtimes.compArrow (c : ∀ {A C : Env} (v : P.host.Hom A C), P.double.Companion v)
    {A C : P.Ver} (v : A ⟶ C) : (⟨A.env⟩ : P.Hor) ⟶ ⟨C.env⟩ := (c v).f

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

theorem Runtimes.companionFunctor_map₂_bijective
    (c : ∀ {A C : Env} (v : P.host.Hom A C), P.double.Companion v) {A C : P.Ver} (v w : A ⟶ C) :
    Function.Bijective fun α : v ⟶ w => (P.companionFunctor c).map₂ α

theorem Runtimes.isLeftAdjoint_iff {A C : P.Hor} (f : A ⟶ C) :
    IsLeftAdjoint f ↔ ∃ g : C ⟶ A, P.horPay f ≫ P.horPay g = 𝟙 _ ∧
      P.horPay g ≫ P.horPay f = 𝟙 _

theorem Runtimes.fibrant_iff_leftAdjoint : P.double.Fibrant ↔ ∀ {A C : Env} (v : P.host.Hom A C),
    ∃ f : (⟨A⟩ : P.Hor) ⟶ ⟨C⟩, P.horPay f = P.payH v ∧ IsLeftAdjoint f

theorem Runtimes.isLeftAdjoint_companion (h : P.double.Fibrant)
    (c : ∀ {A C : Env} (v : P.host.Hom A C), P.double.Companion v) {A C : P.Ver} (v : A ⟶ C) :
    IsLeftAdjoint ((P.companionFunctor c).map v)

theorem Runtimes.nonempty_sq_iff_hCell {A B C D : Env} {v : P.host.Hom A C} {v' : P.host.Hom B D}
    (c : P.double.Companion v) (c' : P.double.Companion v') (f : P.compile.Hom A B)
    (f' : P.compile.Hom C D) :
    Nonempty (P.double.Sq f f' v v') ↔ Nonempty (P.double.Sq (P.compile.comp f c'.f)
      (P.compile.comp c.f f') (P.host.id A) (P.host.id D))

theorem Runtimes.nonempty_sq_iff_conjoint {A B C D : Env} {v : P.host.Hom A C}
    {v' : P.host.Hom B D} (c : P.double.Conjoint v) (c' : P.double.Companion v')
    (f : P.compile.Hom A B) (f' : P.compile.Hom C D) :
    Nonempty (P.double.Sq f f' v v') ↔ Nonempty (P.double.Sq
      (P.compile.comp c.g (P.compile.comp f c'.f)) f' (P.host.id C) (P.host.id D))

theorem Runtimes.exists_equipment (h : P.double.Fibrant) :
    ∃ c : ∀ {A C : Env} (v : P.host.Hom A C), P.double.Companion v,
      (∀ {A C : P.Ver} (v w : A ⟶ C),
        Function.Bijective fun α : v ⟶ w => (P.companionFunctor c).map₂ α) ∧
      (∀ {A C : P.Ver} (v : A ⟶ C), IsLeftAdjoint ((P.companionFunctor c).map v)) ∧
      ∀ {A B C D : Env} (f : P.compile.Hom A B) (f' : P.compile.Hom C D) (v : P.host.Hom A C)
        (v' : P.host.Hom B D), Nonempty (P.double.Sq f f' v v') ↔
          Nonempty (P.double.Sq (P.compile.comp f (c v').f) (P.compile.comp (c v).f f')
            (P.host.id A) (P.host.id D))
```
