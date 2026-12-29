/-
"On the Eliminability of Isomorphic Intermediate Representations in Polyglot Runtime Boundaries",
Section 5: disjoint address spaces, round-trip calls, and the irreducibility of the two-write
minimum (Theorem 5.2), with the average bound stated after it.

The idea is the paper's: a cell whose required contents differ from its old contents has to be
written, and the cells of the two buffers are different because the regions are disjoint. The
statement about `memcpy` needs two conditions. The host writes only by `memcpy`, and the host's
first phase is fixed before the result is known. `one_memcpy_with_store` and
`one_memcpy_of_known_result` show that both are needed.

The bound on byte-writes holds without the disjointness of the regions, for any two buffers that are
fixed in advance (`writes_lower_bound_of_injective`). The bound of two `memcpy`s does need it
(`one_memcpy_of_overlap`).

A call is a first phase of the host and then one or more rounds, in which the guest runs and the
host acts. So the bounds also hold for a guest that calls functions of the host while it runs.
-/
import Eliminability.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Disjoint
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Eliminability

variable {Cell B : Type*}

/-! ### Memory, byte-writes and `memcpy` -/

section Memory

variable [DecidableEq Cell]

/-- The contents of memory after a list of byte-writes. A byte-write `(c, b)` changes the contents
of the one cell `c` to `b`. -/
def run (m : Cell → B) (ws : List (Cell × B)) : Cell → B :=
  ws.foldl (fun m w => Function.update m w.1 w.2) m

@[simp] lemma run_nil (m : Cell → B) : run m [] = m := rfl

lemma run_cons (m : Cell → B) (w : Cell × B) (ws : List (Cell × B)) :
    run m (w :: ws) = run (Function.update m w.1 w.2) ws := rfl

lemma run_append (m : Cell → B) (ws ws' : List (Cell × B)) :
    run m (ws ++ ws') = run (run m ws) ws' := List.foldl_append

/-- A cell that is not written keeps its contents. -/
lemma run_of_notMem {ws : List (Cell × B)} {c : Cell} (h : c ∉ ws.map Prod.fst) (m : Cell → B) :
    run m ws c = m c := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [run_cons, ih h.2, Function.update_of_ne h.1]

/-- Writes to different cells leave each byte in its cell. -/
lemma run_ofFn {l : ℕ} (d : Fin l ↪ Cell) (v : Fin l → B) (m : Cell → B) (i : Fin l) :
    run m (List.ofFn fun i => (d i, v i)) (d i) = v i := by
  induction l generalizing m with
  | zero => exact i.elim0
  | succ l ih =>
    rw [List.ofFn_succ, run_cons]
    cases i using Fin.cases with
    | zero =>
      rw [run_of_notMem, Function.update_self]
      simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply, not_exists]
      exact fun j hj => Fin.succ_ne_zero j (d.injective hj)
    | succ j => exact ih ((Fin.succEmb l).trans d) (fun i => v i.succ) _ j

end Memory

/-- A `memcpy`: the bytes in the `len` cells `src` are written to the `len` different cells `dst`.
A copy between contiguous blocks is the case in which both are intervals of addresses. -/
structure Memcpy (Cell : Type*) where
  /-- the number of bytes -/
  len : ℕ
  /-- the cells read -/
  src : Fin len → Cell
  /-- the cells written -/
  dst : Fin len ↪ Cell

/-- An operation of the host: it stores one byte that it has computed, or it copies. -/
inductive HostOp (Cell B : Type*)
  | store (c : Cell) (b : B)
  | memcpy (c : Memcpy Cell)

section HostOp

/-- The operation is a `memcpy`. -/
def HostOp.IsMemcpy : HostOp Cell B → Bool
  | store _ _ => false
  | memcpy _ => true

/-- The byte-writes of an operation. A `memcpy` of `len` bytes makes `len` of them. -/
def HostOp.writes (m : Cell → B) : HostOp Cell B → List (Cell × B)
  | store c b => [(c, b)]
  | memcpy c => List.ofFn fun i => (c.dst i, m (c.src i))

/-- The byte-writes of a list of operations, one after the other. -/
def HostOp.writesList [DecidableEq Cell] (m : Cell → B) : List (HostOp Cell B) → List (Cell × B)
  | [] => []
  | op :: ops => op.writes m ++ writesList (run m (op.writes m)) ops

lemma HostOp.writesList_singleton [DecidableEq Cell] (m : Cell → B) (op : HostOp Cell B) :
    HostOp.writesList m [op] = op.writes m := by simp [HostOp.writesList]

/-- A list of stores makes the byte-writes that it lists. -/
lemma HostOp.writesList_store [DecidableEq Cell] (m : Cell → B) (ws : List (Cell × B)) :
    HostOp.writesList m (ws.map fun w => .store w.1 w.2) = ws := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih => rw [List.map_cons, writesList, ih]; rfl

end HostOp

/-! ### Round-trip calls -/

/-- Guest code that reads and writes only cells of `W`: from the contents of `W` it computes a list
of byte-writes to cells of `W`. -/
def Guest (W : Set Cell) (B : Type*) := (W → B) → List (W × B)

/-- The byte-writes of the guest in a given memory. -/
def Guest.writes {W : Set Cell} (g : Guest W B) (m : Cell → B) : List (Cell × B) :=
  (g fun c => m c).map fun w => ((w.1 : Cell), w.2)

/-- Definition 5.1: the host region `H` and the guest region `W` are disjoint, the input buffer is
made of `n` different cells of `W`, and the output buffer of `k` different cells of `H`. -/
structure Separated (H W : Set Cell) {n k : ℕ} (inBuf : Fin n → Cell) (outBuf : Fin k → Cell) :
    Prop where
  disjoint : Disjoint H W
  in_mem : ∀ i, inBuf i ∈ W
  in_inj : Function.Injective inBuf
  out_mem : ∀ i, outBuf i ∈ H
  out_inj : Function.Injective outBuf

variable [DecidableEq Cell] {n k : ℕ}

/-- The byte-writes of a list of rounds, in order. In a round the guest runs and then the host
acts. -/
def roundWrites {W : Set Cell} (m : Cell → B) :
    List (Guest W B × List (HostOp Cell B)) → List (Cell × B)
  | [] => []
  | (g, ops) :: rs =>
    let ws := g.writes m ++ HostOp.writesList (run m (g.writes m)) ops
    ws ++ roundWrites (run m ws) rs

/-- Definition 5.1: a round-trip call with input `x` and result `y`, from the memory `m₀`. The host
acts, and then come one or more rounds in which the guest runs and the host acts. One round is the
usual call. There are more rounds if the guest calls functions of the host before it returns. The
input buffer holds `x` when the guest starts, and the output buffer holds `y` at the end. The
buffers are fixed in advance: they do not depend on `x` and `y`. The last condition of Definition
5.1, that the first phase does not depend on `y`, is not a field, because it compares calls with
different results. It is the order of the quantifiers in `two_memcpys`. -/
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

section RoundTrip

variable {H W : Set Cell} {inBuf : Fin n → Cell} {outBuf : Fin k → Cell} {m₀ : Cell → B}
  {x : Fin n → B} {y : Fin k → B} (r : RoundTrip W inBuf outBuf m₀ x y)

/-- The memory when the guest starts. -/
def RoundTrip.mem₁ : Cell → B := run m₀ (HostOp.writesList m₀ r.before)

/-- All byte-writes of the call, in order. -/
def RoundTrip.trace : List (Cell × B) :=
  HostOp.writesList m₀ r.before ++ roundWrites r.mem₁ r.rounds

/-- The number of byte-writes that the call performs, those of the guest included. -/
def RoundTrip.writes : ℕ := r.trace.length

/-- What the host does after the guest has started. -/
def RoundTrip.after : List (HostOp Cell B) := r.rounds.flatMap Prod.snd

/-- The number of `memcpy` operations of the host. -/
def RoundTrip.memcpys : ℕ := (r.before ++ r.after).countP HostOp.IsMemcpy

lemma RoundTrip.run_trace (c : Cell) :
    run m₀ r.trace c = run r.mem₁ (roundWrites r.mem₁ r.rounds) c := by
  rw [trace, run_append]; rfl

omit [DecidableEq Cell] in
lemma Guest.notMem_writes (g : Guest W B) (m : Cell → B) {c : Cell} (hc : c ∉ W) :
    c ∉ (g.writes m).map Prod.fst := by
  rw [Guest.writes, List.map_map, List.mem_map]
  rintro ⟨w, -, hw⟩
  exact hc (hw ▸ w.1.2)

/-- If the host does nothing in the rounds, the cells outside `W` keep their contents. -/
lemma run_roundWrites_of_notMem {c : Cell} (hc : c ∉ W) :
    ∀ (rs : List (Guest W B × List (HostOp Cell B))) (m : Cell → B), rs.flatMap Prod.snd = [] →
      run m (roundWrites m rs) c = m c
  | [], _, _ => rfl
  | (g, ops) :: rs, m, h => by
    rw [List.flatMap_cons, List.append_eq_nil_iff] at h
    obtain ⟨rfl, h⟩ : ops = [] ∧ _ := h
    simp only [roundWrites, HostOp.writesList, List.append_nil]
    rw [run_append, run_roundWrites_of_notMem hc rs _ h, run_of_notMem (g.notMem_writes m hc)]

/-- Every cell of a buffer whose required contents differ from its old contents is written, and
these cells are different. -/
theorem RoundTrip.card_add_card_le [DecidableEq B] (sep : Separated H W inBuf outBuf) :
    (Finset.univ.filter fun i => x i ≠ m₀ (inBuf i)).card +
      (Finset.univ.filter fun i => y i ≠ m₀ (outBuf i)).card ≤ r.writes := by
  have hinj : Function.Injective (Sum.elim inBuf outBuf) := by
    refine sep.in_inj.sumElim sep.out_inj fun i j h => ?_
    exact Set.disjoint_left.1 sep.disjoint (h ▸ sep.out_mem j) (sep.in_mem i)
  rw [← Finset.card_disjSum, ← Finset.card_image_of_injective _ hinj, writes,
    ← List.length_map Prod.fst]
  refine le_trans (Finset.card_le_card fun c hc => ?_) (List.toFinset_card_le _)
  rw [List.mem_toFinset]
  by_contra hn
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc
  rcases s with i | i
  · rw [Finset.inl_mem_disjSum, Finset.mem_filter] at hs
    apply hs.2
    rw [← r.input_ready i]
    refine run_of_notMem (fun h => hn ?_) _
    rw [trace, List.map_append]
    exact List.mem_append_left _ h
  · rw [Finset.inr_mem_disjSum, Finset.mem_filter] at hs
    apply hs.2
    rw [← r.output_ready i]
    exact (r.run_trace _).symm.trans (run_of_notMem hn _)

end RoundTrip

/-! ### Theorem 5.2 -/

variable {H W : Set Cell} {inBuf : Fin n → Cell} {outBuf : Fin k → Cell}

/-- **Theorem 5.2, the byte-writes.** Let `H` and `W` satisfy disjoint address-space separation. For
any initial contents `m₀` of memory there are an `n`-byte input `x` and a `k`-byte result `y` for
which every round-trip call performs at least `n + k` byte-writes. The same `x` and `y` work for
every initial memory `m` that agrees with `m₀` on the two buffers, for instance one that holds `x`
in `H`. A byte only has to have two possible values. -/
theorem writes_lower_bound [Nontrivial B] (sep : Separated H W inBuf outBuf) (m₀ : Cell → B) :
    ∃ (x : Fin n → B) (y : Fin k → B), ∀ m : Cell → B, (∀ i, m (inBuf i) = m₀ (inBuf i)) →
      (∀ i, m (outBuf i) = m₀ (outBuf i)) →
      ∀ r : RoundTrip W inBuf outBuf m x y, n + k ≤ r.writes := by
  classical
  choose x hx using fun i => exists_ne (m₀ (inBuf i))
  choose y hy using fun i => exists_ne (m₀ (outBuf i))
  refine ⟨x, y, fun m hm hm' r => ?_⟩
  have h := r.card_add_card_le sep
  rw [Finset.filter_true_of_mem fun i _ => by rw [hm]; exact hx i,
    Finset.filter_true_of_mem fun i _ => by rw [hm']; exact hy i] at h
  simpa using h

/-- The bound on byte-writes does not need disjoint regions. For any two buffers that are fixed in
advance, each made of different cells, there are an input and a result for which every call performs
at least `n + k` byte-writes, also if the buffers overlap or coincide. A cell that lies in both is
written once before the guest starts, to take the input, and once later, to take the result. -/
theorem writes_lower_bound_of_injective [Nontrivial B] {inBuf : Fin n → Cell}
    {outBuf : Fin k → Cell} (hin : Function.Injective inBuf) (hout : Function.Injective outBuf)
    (m₀ : Cell → B) :
    ∃ (x : Fin n → B) (y : Fin k → B), ∀ m : Cell → B, (∀ i, m (inBuf i) = m₀ (inBuf i)) →
      (∀ i, m (outBuf i) = m₀ (outBuf i)) →
      ∀ r : RoundTrip W inBuf outBuf m x y, n + k ≤ r.writes := by
  classical
  choose x hx using fun i => exists_ne (m₀ (inBuf i))
  -- a result byte differs from the input byte in the same cell, if there is one
  have hy : ∀ i, ∃ b : B, (∀ j, inBuf j = outBuf i → b ≠ x j) ∧
      ((∀ j, inBuf j ≠ outBuf i) → b ≠ m₀ (outBuf i)) := fun i => by
    by_cases h : ∃ j, inBuf j = outBuf i
    · obtain ⟨j, hj⟩ := h
      obtain ⟨b, hb⟩ := exists_ne (x j)
      exact ⟨b, fun j' hj' => hin (hj'.trans hj.symm) ▸ hb, fun h => absurd hj (h j)⟩
    · obtain ⟨b, hb⟩ := exists_ne (m₀ (outBuf i))
      exact ⟨b, fun j hj => absurd ⟨j, hj⟩ h, fun _ => hb⟩
  choose y hy hy' using hy
  refine ⟨x, y, fun m hm hm' r => ?_⟩
  -- the cells written before the guest starts, and later
  set w₁ := HostOp.writesList m r.before
  set w₂ := roundWrites r.mem₁ r.rounds
  let c₁ := (w₁.map Prod.fst).toFinset
  let c₂ := (w₂.map Prod.fst).toFinset
  let I := Finset.univ.image inBuf
  let O := Finset.univ.image outBuf
  have hready : ∀ i, r.mem₁ (inBuf i) = x i := r.input_ready
  have hend : ∀ i, run r.mem₁ w₂ (outBuf i) = y i := r.output_ready
  have h₁ : ∀ i, inBuf i ∈ c₁ := fun i => by
    by_contra h
    rw [List.mem_toFinset] at h
    exact hx i ((hready i).symm.trans ((run_of_notMem h _).trans (hm i)))
  have h₂ : ∀ i, (∃ j, inBuf j = outBuf i) → outBuf i ∈ c₂ := by
    rintro i ⟨j, hj⟩
    by_contra h
    rw [List.mem_toFinset] at h
    exact hy i j hj ((hend i).symm.trans ((run_of_notMem h _).trans (hj ▸ hready j)))
  have h₃ : ∀ i, outBuf i ∈ c₁ ∪ c₂ := fun i => by
    by_cases h : ∃ j, inBuf j = outBuf i
    · exact Finset.mem_union_right _ (h₂ i h)
    · by_contra h'
      rw [Finset.notMem_union, List.mem_toFinset, List.mem_toFinset] at h'
      refine hy' i (fun j hj => h ⟨j, hj⟩) ((hend i).symm.trans ?_)
      exact (run_of_notMem h'.2 _).trans ((run_of_notMem h'.1 _).trans (hm' i))
  have hu : I ∪ O ⊆ c₁ ∪ c₂ := by
    intro c hc
    rcases Finset.mem_union.1 hc with hc | hc <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    · exact Finset.mem_union_left _ (h₁ i)
    · exact h₃ i
  have hi : I ∩ O ⊆ c₁ ∩ c₂ := by
    intro c hc
    obtain ⟨hc, hc'⟩ := Finset.mem_inter.1 hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hc'
    exact Finset.mem_inter.2 ⟨h₁ j, hi ▸ h₂ i ⟨j, hi.symm⟩⟩
  calc n + k = I.card + O.card := by
        rw [Finset.card_image_of_injective _ hin, Finset.card_image_of_injective _ hout]; simp
    _ = (I ∪ O).card + (I ∩ O).card := (Finset.card_union_add_card_inter _ _).symm
    _ ≤ (c₁ ∪ c₂).card + (c₁ ∩ c₂).card :=
        add_le_add (Finset.card_le_card hu) (Finset.card_le_card hi)
    _ = c₁.card + c₂.card := Finset.card_union_add_card_inter _ _
    _ ≤ w₁.length + w₂.length := add_le_add
        ((List.toFinset_card_le _).trans_eq (List.length_map _))
        ((List.toFinset_card_le _).trans_eq (List.length_map _))
    _ = r.writes := List.length_append.symm

/-- **Theorem 5.2, at least two `memcpy`s.** Let `n, k > 0`. For any initial contents `m₀` there is
an input `x` for which the following holds, in every initial memory `m` that agrees with `m₀` on the
input buffer. Whatever `memcpy`s the host uses to put `x` in place, there is a result `y` for which
every call that starts in this way, and in which the host writes only by `memcpy`, uses at least
two: at least one before the guest starts and at least one later.

The result comes after the host's first phase, because it exists only after the guest has run. -/
theorem two_memcpys [Nontrivial B] (sep : Separated H W inBuf outBuf) (hn : 0 < n) (hk : 0 < k)
    (m₀ : Cell → B) :
    ∃ x : Fin n → B, ∀ m : Cell → B, (∀ i, m (inBuf i) = m₀ (inBuf i)) →
      ∀ before : List (HostOp Cell B), (∀ op ∈ before, op.IsMemcpy) →
      ∃ y : Fin k → B, ∀ r : RoundTrip W inBuf outBuf m x y, r.before = before →
        (∀ op ∈ r.after, op.IsMemcpy) → 1 ≤ r.before.countP HostOp.IsMemcpy ∧
          1 ≤ r.after.countP HostOp.IsMemcpy ∧ 2 ≤ r.memcpys := by
  choose x hx using fun i => exists_ne (m₀ (inBuf i))
  refine ⟨x, fun m hm before hb => ?_⟩
  choose y hy using fun i => exists_ne (run m (HostOp.writesList m before) (outBuf i))
  refine ⟨y, fun r hr ha => ?_⟩
  subst hr
  -- without a first copy the input is not in place
  have h1 : r.before ≠ [] := fun h => by
    have := r.input_ready ⟨0, hn⟩
    rw [h] at this
    exact hx ⟨0, hn⟩ (this.symm.trans (hm _))
  -- without a second copy the output buffer is as the first phase left it
  have h2 : r.after ≠ [] := fun h => by
    refine hy ⟨0, hk⟩ ((r.output_ready ⟨0, hk⟩).symm.trans ?_)
    exact run_roundWrites_of_notMem
      (Set.disjoint_left.1 sep.disjoint (sep.out_mem ⟨0, hk⟩)) _ _ h
  have h3 := List.length_pos_iff.2 h1
  have h4 := List.length_pos_iff.2 h2
  rw [RoundTrip.memcpys, List.countP_append, List.countP_eq_length.2 hb, List.countP_eq_length.2 ha]
  omega

/-- **Theorem 5.2, two `memcpy`s suffice.** Suppose that the memory holds the input `x` in the cells
`src`, and that the guest, started with `x` in the input buffer, leaves the result `y` in the cells
`res`. Then copying `n` bytes from `src` to the input buffer, running the guest, and copying `k`
bytes from `res` to the output buffer is a round-trip call. The host makes two `memcpy`s and no
other write, and these are `n + k` byte-writes besides those of the guest. If the blocks are
contiguous, so are the copies. -/
theorem two_memcpys_suffice (sep : Separated H W inBuf outBuf) (m₀ : Cell → B) (x : Fin n → B)
    (y : Fin k → B) (src : Fin n → Cell) (hsrc : ∀ i, m₀ (src i) = x i) (res : Fin k → Cell)
    (g : Guest W B)
    (hg : ∀ m : Cell → B, (∀ i, m (inBuf i) = x i) → (∀ c ∉ Set.range inBuf, m c = m₀ c) →
      ∀ i, run m (g.writes m) (res i) = y i) :
    ∃ r : RoundTrip W inBuf outBuf m₀ x y,
      r.before = [.memcpy ⟨n, src, ⟨inBuf, sep.in_inj⟩⟩] ∧
      r.rounds = [(g, [.memcpy ⟨k, res, ⟨outBuf, sep.out_inj⟩⟩])] ∧
      r.memcpys = 2 ∧ r.writes = n + k + (g.writes r.mem₁).length := by
  let c₁ : HostOp Cell B := .memcpy ⟨n, src, ⟨inBuf, sep.in_inj⟩⟩
  let c₂ : HostOp Cell B := .memcpy ⟨k, res, ⟨outBuf, sep.out_inj⟩⟩
  have h₁ : ∀ i, run m₀ (c₁.writes m₀) (inBuf i) = x i := fun i =>
    (run_ofFn ⟨inBuf, sep.in_inj⟩ (fun i => m₀ (src i)) m₀ i).trans (hsrc i)
  have h₁' : ∀ c ∉ Set.range inBuf, run m₀ (c₁.writes m₀) c = m₀ c := fun c hc => by
    refine run_of_notMem (fun h => hc ?_) _
    simp only [c₁, HostOp.writes, List.map_ofFn, List.mem_ofFn] at h
    exact h
  have w : HostOp.writesList m₀ [c₁] = c₁.writes m₀ := HostOp.writesList_singleton _ _
  refine ⟨⟨[c₁], [(g, [c₂])], by simp, fun i => ?_, fun i => ?_⟩, rfl, rfl, rfl, ?_⟩
  · rw [w]; exact h₁ i
  · simp only [w, roundWrites, HostOp.writesList_singleton, List.append_nil]
    rw [run_append]
    refine (run_ofFn ⟨outBuf, sep.out_inj⟩ _ _ i).trans ?_
    exact hg _ h₁ h₁' i
  · simp only [RoundTrip.writes, RoundTrip.trace, roundWrites, HostOp.writesList_singleton,
      List.append_nil, List.length_append]
    simp only [c₁, c₂, HostOp.writes, List.length_ofFn]
    omega

/-- Two `memcpy`s suffice for every result, with the same first phase, as in the order of
`two_memcpys`. The memory holds the input `x` somewhere, and `W` has room for `k` bytes. -/
theorem exists_two_memcpys (sep : Separated H W inBuf outBuf) (m₀ : Cell → B) (x : Fin n → B)
    (src : Fin n → Cell) (hsrc : ∀ i, m₀ (src i) = x i) (res : Fin k ↪ W) :
    ∃ before : List (HostOp Cell B), (∀ op ∈ before, op.IsMemcpy) ∧
      ∀ y : Fin k → B, ∃ r : RoundTrip W inBuf outBuf m₀ x y, r.before = before ∧
        (∀ op ∈ r.after, op.IsMemcpy) ∧ r.memcpys = 2 := by
  refine ⟨[.memcpy ⟨n, src, ⟨inBuf, sep.in_inj⟩⟩], by simp [HostOp.IsMemcpy], fun y => ?_⟩
  obtain ⟨r, h1, h2, h3, -⟩ := two_memcpys_suffice sep m₀ x y src hsrc (fun i => res i)
    (fun _ => List.ofFn fun i => (res i, y i)) fun m _ _ i => by
      have := run_ofFn (res.trans (Function.Embedding.subtype _)) y m i
      simp only [Guest.writes, List.map_ofFn]
      exact this
  exact ⟨r, h1, by simp [RoundTrip.after, h2, HostOp.IsMemcpy], h3⟩

/-- The bound `n + k` is reached, also for the worst input: a guest that returns its input without
moving it writes nothing, and the two copies are all the byte-writes of the call. -/
theorem echo_writes {outBuf : Fin n → Cell} (sep : Separated H W inBuf outBuf) (m₀ : Cell → B)
    (x : Fin n → B) (src : Fin n → Cell) (hsrc : ∀ i, m₀ (src i) = x i) :
    ∃ r : RoundTrip W inBuf outBuf m₀ x x, r.memcpys = 2 ∧ r.writes = n + n := by
  obtain ⟨r, -, -, h, h'⟩ := two_memcpys_suffice sep m₀ x x src hsrc inBuf (fun _ => [])
    fun m h _ i => h i
  exact ⟨r, h, h'⟩

/-! ### What the statement about `memcpy` needs -/

/-- If the host may also store bytes that it has computed, one `memcpy` is enough, for every input
and every result. The host stores the `n` input bytes in `W`, the guest leaves the result in the
cells `res` of `W`, and one `memcpy` brings it to the output buffer. This is the host of the text
after the theorem that "serializes straight into `W`". It still makes `n + k` byte-writes besides
those of the guest. -/
theorem one_memcpy_with_store (sep : Separated H W inBuf outBuf) (m₀ : Cell → B) (x : Fin n → B)
    (y : Fin k → B) (res : Fin k ↪ W) :
    ∃ r : RoundTrip W inBuf outBuf m₀ x y, r.memcpys = 1 ∧ r.writes = n + k + k := by
  let ws : List (Cell × B) := List.ofFn fun i => (inBuf i, x i)
  let g : Guest W B := fun _ => List.ofFn fun i => (res i, y i)
  have hg : ∀ m : Cell → B, g.writes m = List.ofFn fun i => ((res i : Cell), y i) := fun m => by
    simp only [g, Guest.writes, List.map_ofFn]; rfl
  refine ⟨⟨ws.map fun w => .store w.1 w.2,
    [(g, [.memcpy ⟨k, fun i => res i, ⟨outBuf, sep.out_inj⟩⟩])], by simp, fun i => ?_,
    fun i => ?_⟩, ?_, ?_⟩
  · rw [HostOp.writesList_store]
    exact run_ofFn ⟨inBuf, sep.in_inj⟩ x m₀ i
  · simp only [roundWrites, HostOp.writesList_singleton, List.append_nil]
    rw [run_append]
    refine (run_ofFn ⟨outBuf, sep.out_inj⟩ _ _ i).trans ?_
    rw [hg]
    exact run_ofFn (res.trans (Function.Embedding.subtype _)) y _ i
  · have : (ws.map fun w => (HostOp.store w.1 w.2 : HostOp Cell B)).countP HostOp.IsMemcpy = 0 := by
      rw [List.countP_eq_zero]
      intro op hop
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hop
      simp [HostOp.IsMemcpy]
    rw [RoundTrip.memcpys, List.countP_append, this]
    rfl
  · simp only [RoundTrip.writes, RoundTrip.trace, roundWrites, HostOp.writesList_singleton,
      HostOp.writesList_store, List.append_nil, List.length_append, hg]
    simp only [ws, HostOp.writes, List.length_ofFn]
    omega

/-- If the result is known before the call, one `memcpy` can be enough. Here the input and the
result have one byte. In the given memory every pair of bytes lies somewhere in two neighbouring
cells, and the output buffer is the cell `131072` next to the input buffer `131073`, which is all
of `W`. So for every input and every result a single copy of a contiguous block of two bytes fills
both buffers. The order "input, first phase, result" in `two_memcpys` is therefore needed. -/
theorem one_memcpy_of_known_result :
    ∃ (m₀ : Fin 131074 → Byte) (inBuf outBuf : Fin 1 → Fin 131074),
      Separated {c | c ≠ 131073} {131073} inBuf outBuf ∧ ∀ x y : Fin 1 → Byte,
        ∃ (r : RoundTrip {131073} inBuf outBuf m₀ x y) (c : Memcpy (Fin 131074)) (s d : ℕ),
          r.before = [.memcpy c] ∧ r.after = [] ∧ r.memcpys = 1 ∧
            ∀ i, (c.src i : ℕ) = s + i ∧ (c.dst i : ℕ) = d + i := by
  let m₀ : Fin 131074 → Byte := fun c =>
    if c.val % 2 = 0 then Fin.ofNat 256 (c.val / 512) else Fin.ofNat 256 (c.val / 2)
  refine ⟨m₀, fun _ => 131073, fun _ => 131072, ⟨?_, fun _ => rfl, fun _ _ _ =>
    Subsingleton.elim _ _, fun _ => ?_, fun _ _ _ => Subsingleton.elim _ _⟩, fun x y => ?_⟩
  · exact Set.disjoint_left.2 fun c h h' => h h'
  · exact fun h => absurd (congrArg Fin.val h) (by decide)
  have hx := (x 0).2
  have hy := (y 0).2
  let s := 2 * (256 * (y 0).val + (x 0).val)
  let src : Fin 2 → Fin 131074 := fun i => ⟨s + i, by have := i.2; omega⟩
  let dst : Fin 2 ↪ Fin 131074 := ⟨fun i => ⟨131072 + i, by have := i.2; omega⟩,
    fun i j h => Fin.ext (by have := congrArg Fin.val h; simp only at this; omega)⟩
  have h0 : m₀ (src 0) = y 0 := by
    have h1 : (src 0).val = s := rfl
    simp only [m₀, h1]
    rw [ite_eq_left (by omega)]
    exact Fin.ext (by simp only [Fin.ofNat]; omega)
  have h1 : m₀ (src 1) = x 0 := by
    have h1 : (src 1).val = s + 1 := rfl
    simp only [m₀, h1]
    rw [ite_eq_right (by omega)]
    exact Fin.ext (by simp only [Fin.ofNat]; omega)
  have hrun : ∀ i, run m₀ (HostOp.writesList m₀ [.memcpy ⟨2, src, dst⟩]) (dst i) = m₀ (src i) :=
    fun i => by
      rw [HostOp.writesList_singleton]
      exact run_ofFn dst (fun i => m₀ (src i)) m₀ i
  refine ⟨⟨[.memcpy ⟨2, src, dst⟩], [(fun _ => [], [])], by simp, fun i => ?_, fun i => ?_⟩,
    ⟨2, src, dst⟩, s, 131072, rfl, rfl, rfl, fun i => ⟨rfl, rfl⟩⟩
  · obtain rfl := Subsingleton.elim i 0
    exact (hrun 1).trans h1
  · obtain rfl := Subsingleton.elim i 0
    exact (hrun 0).trans h0

/-- The bound of two `memcpy`s does need the regions to be disjoint. If the output buffer lies in
the guest's region, the guest can write the result there itself. One `memcpy` is then enough for
every input `x` that the memory holds and for every result `y`, with the same first phase. -/
theorem one_memcpy_of_overlap (hin : Function.Injective inBuf) (hout : Function.Injective outBuf)
    (hW : ∀ i, outBuf i ∈ W) (m₀ : Cell → B) (x : Fin n → B) (src : Fin n → Cell)
    (hsrc : ∀ i, m₀ (src i) = x i) :
    ∃ before : List (HostOp Cell B), (∀ op ∈ before, op.IsMemcpy) ∧
      ∀ y : Fin k → B, ∃ r : RoundTrip W inBuf outBuf m₀ x y, r.before = before ∧ r.after = [] ∧
        r.memcpys = 1 := by
  refine ⟨[.memcpy ⟨n, src, ⟨inBuf, hin⟩⟩], by simp [HostOp.IsMemcpy], fun y => ⟨⟨_,
    [(fun _ => List.ofFn fun i => (⟨outBuf i, hW i⟩, y i), [])], by simp, fun i => ?_,
    fun i => ?_⟩, rfl, rfl, rfl⟩⟩
  · rw [HostOp.writesList_singleton]
    exact (run_ofFn ⟨inBuf, hin⟩ (fun i => m₀ (src i)) m₀ i).trans (hsrc i)
  · simp only [roundWrites, HostOp.writesList, Guest.writes, List.map_ofFn, List.append_nil]
    exact run_ofFn ⟨outBuf, hout⟩ y _ i

/-! ### The average over random inputs and results -/

/-- Summing a function of one coordinate over all functions `ι → B`. -/
lemma card_mul_sum_apply {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype B] (i : ι) (g : B → ℝ) :
    (Fintype.card B : ℝ) * ∑ x : ι → B, g (x i) =
      (Fintype.card B : ℝ) ^ Fintype.card ι * ∑ b, g b := by
  have e := Equiv.funSplitAt i B
  have h1 : ∑ x : ι → B, g (x i) = ∑ p : B × ({j // j ≠ i} → B), g p.1 :=
    Fintype.sum_equiv (Equiv.funSplitAt i B) _ _ fun x => rfl
  have h2 : (Fintype.card B : ℝ) ^ Fintype.card ι =
      Fintype.card B * Fintype.card ({j // j ≠ i} → B) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Fintype.card_prod, ← Fintype.card_congr e,
      Fintype.card_fun]
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_assoc]

/-- A random byte differs from an old one with probability `1 - 1/|B|`, so a random sequence of
`l` bytes differs from the old contents in `(1 - 1/|B|) l` places on average. -/
lemma sum_card_ne [Fintype B] [DecidableEq B] [Nonempty B] {l : ℕ} (a : Fin l → B) :
    ∑ x : Fin l → B, ((Finset.univ.filter fun i => x i ≠ a i).card : ℝ) =
      (Fintype.card B : ℝ) ^ l * ((1 - 1 / Fintype.card B) * l) := by
  have hq : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ i, ∑ x : Fin l → B, (if x i ≠ a i then (1 : ℝ) else 0) =
      (Fintype.card B : ℝ) ^ l * (1 - 1 / Fintype.card B) := by
    intro i
    have h1 := card_mul_sum_apply (B := B) i fun b => if b ≠ a i then (1 : ℝ) else 0
    have h2 : ∑ b : B, (if b ≠ a i then (1 : ℝ) else 0) = Fintype.card B - 1 := by
      have : ∀ b : B, (if b ≠ a i then (1 : ℝ) else 0) = 1 - if b = a i then 1 else 0 := by
        intro b; split_ifs <;> simp_all
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp
    rw [h2, Fintype.card_fin] at h1
    apply mul_left_cancel₀ hq
    rw [h1]
    field_simp
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The average bound stated after Theorem 5.2, for a byte with `|B|` values. For each input `x` and
each result `y` let `r x y` be a round-trip call, from a memory whose two buffers hold old contents
`a` and `b` that do not depend on `x` and `y`. For uniformly random `x` and `y` the expected number
of byte-writes is at least `(1 - 1/|B|)(n + k)`. -/
theorem expected_writes [Fintype B] [Nonempty B] (sep : Separated H W inBuf outBuf)
    (a : Fin n → B) (b : Fin k → B) (m : (Fin n → B) → (Fin k → B) → Cell → B)
    (hm : ∀ x y i, m x y (inBuf i) = a i) (hm' : ∀ x y i, m x y (outBuf i) = b i)
    (r : ∀ x y, RoundTrip W inBuf outBuf (m x y) x y) :
    (1 - 1 / (Fintype.card B : ℝ)) * (n + k) ≤
      (∑ x, ∑ y, ((r x y).writes : ℝ)) / (Fintype.card ((Fin n → B) × (Fin k → B)) : ℝ) := by
  classical
  have hq : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, le_div_iff₀ (by positivity)]
  have h : ∑ x : Fin n → B, ∑ y : Fin k → B,
      (((Finset.univ.filter fun i => x i ≠ a i).card : ℝ) +
        ((Finset.univ.filter fun i => y i ≠ b i).card : ℝ)) ≤
      ∑ x, ∑ y, ((r x y).writes : ℝ) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have := (r x y).card_add_card_le sep
    simp only [hm, hm'] at this
    exact_mod_cast this
  refine le_trans (le_of_eq ?_) h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, sum_card_ne, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  ring

/-- The average bound for bytes: at least `255/256 (n + k)` byte-writes in expectation. -/
theorem expected_writes_byte (sep : Separated H W inBuf outBuf)
    (a : Fin n → Byte) (b : Fin k → Byte) (m : (Fin n → Byte) → (Fin k → Byte) → Cell → Byte)
    (hm : ∀ x y i, m x y (inBuf i) = a i) (hm' : ∀ x y i, m x y (outBuf i) = b i)
    (r : ∀ x y, RoundTrip W inBuf outBuf (m x y) x y) :
    (255 / 256 : ℝ) * (n + k) ≤
      (∑ x, ∑ y, ((r x y).writes : ℝ)) /
        (Fintype.card ((Fin n → Byte) × (Fin k → Byte)) : ℝ) := by
  have h := expected_writes sep a b m hm hm' r
  rw [Fintype.card_fin] at h
  norm_num at h ⊢
  exact h

end Eliminability
