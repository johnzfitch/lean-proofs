/-
"On the Eliminability of Isomorphic Intermediate Representations in Polyglot Runtime Boundaries",
the sentence after Theorem 4.2: the hypothesis of part (c), that every payload isomorphism makes a
copy, holds when the two spaces live in disjoint address spaces and the payload is not already in
place.

`MemoryOps.one_le_copies` is the general reason. If operations that are not copies leave the memory
unchanged, a payload isomorphism without a copy leaves the bytes where they are. `bufferOps` is an
instance of `Rep` in which the spaces are buffers in one memory, as in Section 5. It satisfies all
hypotheses of Theorem 4.2, so they can hold together.
-/
import Eliminability.Factorization
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Embedding.Basic

namespace Eliminability

open CategoryTheory

universe v u w

section General

variable {V : Type u} [Quiver.{v} V] (O : MemoryOps.{v, u, w} V)

/-- **Text after Theorem 4.2, the hypothesis of (c).** Let every representation have a memory state,
let each space `a` read its content from the memory by `content a`, and let only copies change the
memory. If some state `x` of `a` does not have its payload already in place in `b`, then every
payload isomorphism `a → b` makes at least one copy. -/
theorem MemoryOps.one_le_copies {Mem : Type*} (state : ∀ {a : V}, O.Carrier a → Mem)
    (content : V → Mem → Bytes)
    (hbytes : ∀ {a : V} (x : O.Carrier a), O.bytes x = content a (state x))
    (hop : ∀ {a b : V} (e : a ⟶ b), O.kind e ≠ .copy → ∀ x, state (O.act e x) = state x)
    {a b : V} (x : O.Carrier a) (hx : content b (state x) ≠ content a (state x))
    (p : Quiver.Path a b) (hp : O.model.PayloadIso (A := a) (B := b) p) :
    1 ≤ O.model.cost (A := a) (B := b) p 0 := by
  by_contra hc
  have key : ∀ {b : V} (p : Quiver.Path a b), pathCost (fun e => (O.kind e).cost) p 0 = 0 →
      state (O.run p x) = state x := by
    intro b p
    induction p with
    | nil => intro _; rw [O.run_nil]
    | cons p e ih =>
      intro h
      rw [pathCost_cons, Pi.add_apply, Nat.add_eq_zero_iff] at h
      rw [O.run_cons, hop e (fun hk => ?_), ih h.1]
      rw [hk] at h
      exact absurd h.2 (by decide)
  have h1 := key p (Nat.eq_zero_of_not_pos hc)
  have h2 := ((O.model.payloadIso_iff (A := a) (B := b) p).1 hp).2 ⟨O.bytes x, x, rfl⟩
  rw [O.model_map p x] at h2
  change O.bytes (O.run p x) = O.bytes x at h2
  rw [hbytes, hbytes, h1] at h2
  exact hx h2

end General

/-! ### Buffers in one memory -/

/-- A buffer of `l` cells. -/
def Buffer (Cell : Type u) (l : ℕ) : Type u := Fin l ↪ Cell

variable {Cell : Type u} {l : ℕ}

/-- The operations between buffers: a copy from one buffer to another, and an allocation or a call,
which leave the data in their buffer. -/
inductive BufferOp : Buffer Cell l → Buffer Cell l → Type u
  | copy (a b : Buffer Cell l) : BufferOp a b
  | alloc (a : Buffer Cell l) : BufferOp a a
  | dispatch (a : Buffer Cell l) : BufferOp a a

instance : Quiver (Buffer Cell l) := ⟨BufferOp⟩

/-- What an operation counts for. -/
def BufferOp.kind : ∀ {a b : Buffer Cell l}, BufferOp a b → OpKind
  | _, _, .copy _ _ => .copy
  | _, _, .alloc _ => .alloc
  | _, _, .dispatch _ => .dispatch

/-- The byte content of a buffer in a given memory. -/
def Buffer.read (a : Buffer Cell l) (m : Cell → Byte) : Bytes := List.ofFn fun i => m (a.1 i)

open Classical in
/-- The memory after an operation. A copy writes the bytes of `a` to `b`, and the other operations
do not change the memory. -/
noncomputable def BufferOp.act : ∀ {a b : Buffer Cell l}, BufferOp a b →
    (Cell → Byte) → Cell → Byte
  | _, _, .copy a b, m => fun c => if h : ∃ i, b.1 i = c then m (a.1 h.choose) else m c
  | _, _, .alloc _, m => m
  | _, _, .dispatch _, m => m

/-- Every operation leaves in its target buffer the bytes of its source buffer. -/
lemma BufferOp.read_act {a b : Buffer Cell l} (e : BufferOp a b) (m : Cell → Byte) :
    b.read (e.act m) = a.read m := by
  cases e with
  | copy =>
    refine congrArg List.ofFn (funext fun i => ?_)
    have h : ∃ j, b.1 j = b.1 i := ⟨i, rfl⟩
    simp only [act]
    rw [dite_eq_left h, b.2 h.choose_spec]
  | alloc => rfl
  | dispatch => rfl

/-- An instance of `Rep` in the memory of Section 5. The spaces are buffers of `l` cells, a
representation in a buffer is a state of the whole memory, and its byte content is what the memory
holds in the buffer. -/
noncomputable def bufferOps (Cell : Type u) (l : ℕ) : MemoryOps (Buffer Cell l) where
  Carrier _ := Cell → Byte
  bytes {a} m := a.read m
  kind e := BufferOp.kind e
  act e := BufferOp.act e
  act_congr e m m' h := by rw [BufferOp.read_act, BufferOp.read_act, h]

lemma bufferOps_read_run {a b : Buffer Cell l} (p : Quiver.Path a b) (m : Cell → Byte) :
    b.read ((bufferOps Cell l).run p m) = a.read m := by
  induction p with
  | nil => exact congrArg a.read ((bufferOps Cell l).run_nil (a := a) m)
  | cons p e ih =>
    refine (congrArg (Buffer.read _) ((bufferOps Cell l).run_cons p e m)).trans ?_
    exact (BufferOp.read_act e _).trans ih

/-- In this instance every morphism is a payload isomorphism. -/
lemma bufferOps_payloadIso {a b : Buffer Cell l} (p : Quiver.Path a b) :
    (bufferOps Cell l).model.PayloadIso (A := a) (B := b) p := by
  have sub : ∀ a b : Buffer Cell l, Set.range a.read ⊆ Set.range b.read := by
    rintro a b _ ⟨m, rfl⟩
    exact ⟨(BufferOp.copy a b).act m, BufferOp.read_act _ m⟩
  refine ((bufferOps Cell l).model.payloadIso_iff (A := a) (B := b) p).2
    ⟨ByteSeq.ext ((sub a b).antisymm (sub b a)), ?_⟩
  rintro ⟨_, m, rfl⟩
  exact (congrArg Subtype.val ((bufferOps Cell l).model_map p m)).trans (bufferOps_read_run p m)

/-- The direct transfer from one buffer to another, one copy. -/
def directCopy (a b : Buffer Cell l) : Quiver.Path a b := Quiver.Path.nil.cons (.copy a b)

lemma cost_directCopy (a b : Buffer Cell l) :
    (bufferOps Cell l).model.cost (A := a) (B := b) (directCopy a b) = ![1, 0, 0] := by
  change pathCost _ (Quiver.Path.nil.cons _) = _
  rw [pathCost_cons, pathCost_nil, zero_add]; rfl

/-- **Theorem 4.2 (c) for buffers in disjoint regions.** Between two disjoint buffers of `l > 0`
cells every payload isomorphism makes at least one copy, because in some state of the memory the
payload is not already in place. So one copy has the least cost. -/
theorem directCopy_least {a b : Buffer Cell l} (hl : 0 < l)
    (h : Disjoint (Set.range a.1) (Set.range b.1)) :
    let M := (bufferOps Cell l).model
    (∀ ψ : Quiver.Path a b, M.PayloadIso (A := a) (B := b) ψ → 1 ≤ M.cost (A := a) (B := b) ψ 0) ∧
    IsLeast {c | ∃ ψ : Quiver.Path a b, M.PayloadIso (A := a) (B := b) ψ ∧
      M.cost (A := a) (B := b) ψ = c} ![1, 0, 0] := by
  classical
  intro M
  have hc : ∀ ψ : Quiver.Path a b, M.PayloadIso (A := a) (B := b) ψ →
      1 ≤ M.cost (A := a) (B := b) ψ 0 := by
    refine (bufferOps Cell l).one_le_copies (Mem := Cell → Byte) (fun m => m)
      (fun a m => a.read m) (fun _ => rfl) (fun e he m => ?_)
      (fun c => if c ∈ Set.range a.1 then 1 else 0) (fun e => ?_)
    · cases e with
      | copy => exact absurd rfl he
      | alloc => rfl
      | dispatch => rfl
    · have h1 := congrFun (List.ofFn_injective e) ⟨0, hl⟩
      simp only [Set.mem_range_self, ite_true] at h1
      rw [ite_eq_right (Set.disjoint_right.1 h (Set.mem_range_self _))] at h1
      exact absurd h1 (by decide)
  refine ⟨hc, ?_⟩
  have := CostModel.direct_least (M := M) (A := a) (B := b) (directCopy a b)
    (bufferOps_payloadIso _) (cost_directCopy a b) hc
  rwa [cost_directCopy] at this

/-- **Theorem 4.2 (a) and (b) for buffers.** In this instance the hypotheses on payloads and the
direct transfer are there for every chain, so any two or more consecutive factors that each make a
copy can be replaced by one copy. -/
theorem directCopy_factorization {n : ℕ} (S : ComposableArrows (Paths (Buffer Cell l)) n)
    {a b : Fin (n + 1)} (h : a < b) (hab : (a : ℕ) + 1 < b) :
    let M := (bufferOps Cell l).model
    (∀ k ∈ steps a b, 1 ≤ M.cost (factor S k) 0) →
    ∃ δ : S.obj a ⟶ S.obj b, M.PayloadIso δ ∧ M.cost δ = ![1, 0, 0] ∧
      M.U.map δ = M.U.map (between S h.le) ∧ M.cost δ ≤ M.minCost S h ∧
      M.minCost S h < M.cost (between S h.le) ∧
      M.cost δ 0 + (b - a - 1) ≤ M.cost (between S h.le) 0 := by
  intro M hcopy
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := CostModel.factorization (M := M) S h hab
    (fun k _ => bufferOps_payloadIso _) hcopy (directCopy _ _) (bufferOps_payloadIso _)
    (cost_directCopy _ _)
  exact ⟨directCopy _ _, bufferOps_payloadIso _, cost_directCopy _ _, h1, h2, h4 ▸ h3, h5⟩

end Eliminability
