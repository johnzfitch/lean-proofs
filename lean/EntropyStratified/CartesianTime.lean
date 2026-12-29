/-
"Entropy-Stratified Filesystem Reconstruction", Appendix A.3, Proposition A.2, the time bound.

The stack algorithm builds the Cartesian tree of a sequence from left to right. The stack holds the
right spine of the tree built so far. A new entry removes the larger entries from the top of the
stack and takes them as its left subtree. A second pass contracts the edges that join equal values.

Lean has no built-in notion of running time, so every function below returns, next to its result,
the number of calls that were made, its own included. Outside the recursive calls, one call compares
two numbers at most once and applies a fixed number of constructors.
-/
import EntropyStratified.CartesianTree

namespace EntropyStratified

/-- The right spine of the tree built so far, lowest node first: the value of each node with its
left subtree. -/
abbrev Spine := List (ℕ × BinaryTree ℕ)

/-! ### The algorithm -/

/-- Remove the entries larger than `x` from the top of the stack. They are joined into one tree,
together with the tree `acc` below the top. Returns the stack that is left, the joined tree, and the
number of calls. -/
def pop (x : ℕ) : BinaryTree ℕ → Spine → Spine × BinaryTree ℕ × ℕ
  | acc, [] => ([], acc, 1)
  | acc, (v, l) :: st =>
    if x < v then
      let r := pop x (.node v l acc) st
      (r.1, r.2.1, r.2.2 + 1)
    else ((v, l) :: st, acc, 1)

/-- Join the whole stack into one tree. Returns the tree and the number of calls. -/
def close : BinaryTree ℕ → Spine → BinaryTree ℕ × ℕ
  | acc, [] => (acc, 1)
  | acc, (v, l) :: st =>
    let r := close (.node v l acc) st
    (r.1, r.2 + 1)

/-- Read the sequence from left to right. Returns the Cartesian tree and the number of calls. -/
def build : Spine → List ℕ → BinaryTree ℕ × ℕ
  | st, [] =>
    let r := close .nil st
    (r.1, r.2 + 1)
  | st, x :: xs =>
    let p := pop x .nil st
    let r := build ((x, p.2.1) :: p.1) xs
    (r.1, p.2.2 + r.2 + 1)

/-- Put the list `children v c` in front of the list `acc`, in one pass from right to left. Returns
the list and the number of calls. -/
def collect (v : ℕ) : BinaryTree ℕ → List OTree → List OTree × ℕ
  | .nil, acc => (acc, 1)
  | .node w l r, acc =>
    if w = v then
      let a := collect v r acc
      let b := collect v l a.1
      (b.1, a.2 + b.2 + 1)
    else
      let a := collect w r []
      let b := collect w l a.1
      (.node b.1 :: acc, a.2 + b.2 + 1)

/-- The whole computation: the Cartesian tree of `D`, and then its contraction. Returns the tree and
the number of calls. -/
def reconstruct (D : List ℕ) : Option OTree × ℕ :=
  let c := build [] D
  match c.1 with
  | .nil => (none, c.2 + 1)
  | .node v l r =>
    let a := collect v r []
    let b := collect v l a.1
    (some (.node b.1), c.2 + a.2 + b.2 + 1)

/-! ### Correctness -/

/-- The part of the sequence that a stack stands for. -/
def flat : Spine → List ℕ
  | [] => []
  | (v, l) :: st => flat st ++ inorder l ++ [v]

/-- What holds of the stack at any time: left subtrees are larger than their nodes, and the values
do not decrease from the bottom to the top. -/
def Good : Spine → Prop
  | [] => True
  | (v, l) :: st => (∀ y ∈ inorder l, v < y) ∧ MinAtRoot l ∧ (∀ e ∈ st, e.1 ≤ v) ∧ Good st

lemma flat_pop (x : ℕ) (acc : BinaryTree ℕ) (st : Spine) :
    flat (pop x acc st).1 ++ inorder (pop x acc st).2.1 = flat st ++ inorder acc := by
  induction st generalizing acc with
  | nil => rfl
  | cons e st ih =>
    obtain ⟨v, l⟩ := e
    rw [pop]
    split_ifs with h
    · simp only [ih, inorder, flat, List.append_assoc, List.singleton_append]
    · rfl

lemma inorder_close (acc : BinaryTree ℕ) (st : Spine) :
    inorder (close acc st).1 = flat st ++ inorder acc := by
  induction st generalizing acc with
  | nil => rfl
  | cons e st ih =>
    obtain ⟨v, l⟩ := e
    simp only [close, ih, inorder, flat, List.append_assoc, List.singleton_append]

lemma inorder_build (st : Spine) (D : List ℕ) : inorder (build st D).1 = flat st ++ D := by
  induction D generalizing st with
  | nil => rw [build, inorder_close]; rfl
  | cons x xs ih =>
    have := flat_pop x .nil st
    simp only [inorder, List.append_nil] at this
    simp only [build, ih, flat]
    rw [this, List.append_assoc, List.singleton_append]

lemma good_pop {x : ℕ} {acc : BinaryTree ℕ} {st : Spine} (hs : Good st) (ha : MinAtRoot acc)
    (hx : ∀ y ∈ inorder acc, x < y) (he : ∀ e ∈ st, ∀ y ∈ inorder acc, e.1 ≤ y) :
    Good (pop x acc st).1 ∧ MinAtRoot (pop x acc st).2.1 ∧
      (∀ y ∈ inorder (pop x acc st).2.1, x < y) ∧ ∀ e ∈ (pop x acc st).1, e.1 ≤ x := by
  induction st generalizing acc with
  | nil => exact ⟨trivial, ha, hx, fun e h => absurd h List.not_mem_nil⟩
  | cons e st ih =>
    obtain ⟨v, l⟩ := e
    obtain ⟨h1, h2, h3, h4⟩ := hs
    rw [pop]
    split_ifs with h
    · refine ih h4 ⟨h1, fun y hy => he _ List.mem_cons_self y hy, h2, ha⟩ ?_ ?_
      · intro y hy
        rw [inorder, List.mem_append, List.mem_cons] at hy
        rcases hy with hy | rfl | hy
        exacts [h.trans (h1 y hy), h, hx y hy]
      · intro e hest y hy
        rw [inorder, List.mem_append, List.mem_cons] at hy
        rcases hy with hy | rfl | hy
        exacts [(h3 e hest).trans (h1 y hy).le, h3 e hest,
          he e (List.mem_cons_of_mem _ hest) y hy]
    · refine ⟨⟨h1, h2, h3, h4⟩, ha, hx, fun e hest => ?_⟩
      rcases List.mem_cons.1 hest with rfl | hest
      exacts [not_lt.1 h, (h3 e hest).trans (not_lt.1 h)]

lemma minAtRoot_close {acc : BinaryTree ℕ} {st : Spine} (hs : Good st) (ha : MinAtRoot acc)
    (he : ∀ e ∈ st, ∀ y ∈ inorder acc, e.1 ≤ y) : MinAtRoot (close acc st).1 := by
  induction st generalizing acc with
  | nil => exact ha
  | cons e st ih =>
    obtain ⟨v, l⟩ := e
    obtain ⟨h1, h2, h3, h4⟩ := hs
    refine ih h4 ⟨h1, fun y hy => he _ List.mem_cons_self y hy, h2, ha⟩ fun e hest y hy => ?_
    rw [inorder, List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    exacts [(h3 e hest).trans (h1 y hy).le, h3 e hest, he e (List.mem_cons_of_mem _ hest) y hy]

lemma minAtRoot_build {st : Spine} (hs : Good st) (D : List ℕ) : MinAtRoot (build st D).1 := by
  induction D generalizing st with
  | nil => exact minAtRoot_close hs trivial fun e _ y hy => absurd hy List.not_mem_nil
  | cons x xs ih =>
    obtain ⟨h1, h2, h3, h4⟩ := good_pop (x := x) (acc := .nil) hs trivial
      (fun y hy => absurd hy List.not_mem_nil) fun e _ y hy => absurd hy List.not_mem_nil
    exact ih ⟨h3, h2, h4, h1⟩

/-- The stack algorithm computes the Cartesian tree. -/
theorem isCartesian_build (D : List ℕ) : IsCartesian (build [] D).1 D :=
  ⟨inorder_build [] D, minAtRoot_build (st := []) trivial D⟩

/-- Every sequence has exactly one Cartesian tree. -/
theorem existsUnique_cartesian (D : List ℕ) : ∃! c, IsCartesian c D :=
  ⟨_, isCartesian_build D, fun _ h => h.unique (isCartesian_build D)⟩

lemma collect_eq (v : ℕ) (c : BinaryTree ℕ) (acc : List OTree) :
    collect v c acc = (children v c ++ acc, 2 * c.numNodes + 1) := by
  induction c generalizing v acc with
  | nil => rfl
  | node w l r hl hr =>
    rw [collect, children]
    split_ifs with h
    · simp only [hl, hr, List.append_assoc, BinaryTree.numNodes, Prod.mk.injEq, true_and]; omega
    · simp only [hl, hr, List.append_nil, BinaryTree.numNodes, Prod.mk.injEq, List.cons_append,
        List.nil_append, true_and]
      omega

/-- The computation returns the contraction of the Cartesian tree. -/
theorem reconstruct_fst {D : List ℕ} {c : BinaryTree ℕ} (h : IsCartesian c D) :
    (reconstruct D).1 = contract c := by
  obtain rfl := h.unique (isCartesian_build D)
  rw [reconstruct]
  cases (build [] D).1 with
  | nil => rfl
  | node v l r => simp only [collect_eq, List.append_nil, contract]

/-! ### The number of steps -/

lemma steps_pop (x : ℕ) (acc : BinaryTree ℕ) (st : Spine) :
    (pop x acc st).2.2 + (pop x acc st).1.length = st.length + 1 := by
  induction st generalizing acc with
  | nil => rfl
  | cons e st ih =>
    obtain ⟨v, l⟩ := e
    rw [pop]
    split_ifs with h
    · have := ih (.node v l acc)
      simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

lemma steps_close (acc : BinaryTree ℕ) (st : Spine) : (close acc st).2 = st.length + 1 := by
  induction st generalizing acc with
  | nil => rfl
  | cons e st ih =>
    obtain ⟨v, l⟩ := e
    simp only [close, ih, List.length_cons]

/-- Every entry is put on the stack once and removed at most once, so the number of calls is linear
in the length of the sequence. -/
lemma steps_build (st : Spine) (D : List ℕ) :
    (build st D).2 = st.length + 3 * D.length + 2 := by
  induction D generalizing st with
  | nil => simp only [build, steps_close, List.length_nil]
  | cons x xs ih =>
    have := steps_pop x .nil st
    simp only [build, ih, List.length_cons]; omega

lemma length_inorder (c : BinaryTree ℕ) : (inorder c).length = c.numNodes := by
  induction c with
  | nil => rfl
  | node v l r hl hr =>
    rw [inorder, List.length_append, List.length_cons, hl, hr, BinaryTree.numNodes]; omega

/-- The computation takes at most `5 m + 3` calls for a sequence of length `m`. -/
theorem steps_reconstruct (D : List ℕ) : (reconstruct D).2 ≤ 5 * D.length + 3 := by
  have h1 := steps_build [] D
  have h2 := length_inorder (build [] D).1
  rw [(isCartesian_build D).1] at h2
  rw [reconstruct]
  cases h : (build [] D).1 with
  | nil => simp only [h1, List.length_nil]; omega
  | node v l r =>
    rw [h, BinaryTree.numNodes] at h2
    simp only [h1, collect_eq, List.length_nil]; omega

/-- Proposition A.2, with the time bound. From the depth sequence of the Euler tour of a rooted
ordered tree `T` with `n` nodes, the computation above, which contracts the Cartesian tree of the
sequence, returns `T` after at most `10 n` calls. -/
theorem cartesian_recovery (T : OTree) :
    (reconstruct (euler 0 T)).1 = some T ∧ (reconstruct (euler 0 T)).2 ≤ 10 * size T := by
  refine ⟨?_, ?_⟩
  · rw [reconstruct_fst (isCartesian_cart 0 T), contract_cart]
  · have h1 := steps_reconstruct (euler 0 T)
    have h2 := length_euler 0 T
    omega

end EntropyStratified
