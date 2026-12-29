/-
"Entropy-Stratified Filesystem Reconstruction", Appendix A.3, Proposition A.2: the depth sequence of
the Euler tour of a rooted ordered tree determines the tree. Contracting every edge of its Cartesian
tree that joins two equal values gives the tree back. The time bound is in `CartesianTime`.

The proof is the paper's, in this form: `cart` writes down the tree that the paper describes, it is
a Cartesian tree of the depth sequence, a sequence has only one Cartesian tree, and contraction of
`cart` gives the tree by induction.
-/
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Tree.Basic

namespace EntropyStratified

/-! ### Trees and Euler tours -/

/-- A rooted ordered tree: a node with the ordered list of the subtrees at its children. -/
inductive OTree : Type
  | node : List OTree → OTree

mutual
/-- The number of nodes. -/
def size : OTree → ℕ
  | .node ts => sizeL ts + 1
/-- The number of nodes of a list of trees. -/
def sizeL : List OTree → ℕ
  | [] => 0
  | t :: ts => size t + sizeL ts

end

mutual
/-- The depth sequence of the Euler tour of a tree whose root has depth `d`: the walk visits the
root, and after the tour of each child it returns to the root. -/
def euler (d : ℕ) : OTree → List ℕ
  | .node ts => d :: eulerL d ts
/-- The part of the tour after the first visit to a node of depth `d` with the given children. -/
def eulerL (d : ℕ) : List OTree → List ℕ
  | [] => []
  | t :: ts => euler (d + 1) t ++ d :: eulerL d ts

end

/-! ### Cartesian trees and contraction -/

/-- The in-order traversal of a binary tree. -/
def inorder : BinaryTree ℕ → List ℕ
  | .nil => []
  | .node v l r => inorder l ++ v :: inorder r

/-- The value of each node is the minimum of its subtree, and it is the leftmost position with this
value: what lies to the left is larger, and what lies to the right is at least as large. -/
def MinAtRoot : BinaryTree ℕ → Prop
  | .nil => True
  | .node v l r => (∀ x ∈ inorder l, v < x) ∧ (∀ x ∈ inorder r, v ≤ x) ∧ MinAtRoot l ∧ MinAtRoot r

/-- `c` is the Cartesian tree of the sequence `D`: its in-order traversal gives `D`, and the value
of each node is the minimum of its subtree, with ties resolved to the leftmost position. -/
def IsCartesian (c : BinaryTree ℕ) (D : List ℕ) : Prop := inorder c = D ∧ MinAtRoot c

/-- When all edges that join equal values are contracted, `children v c` lists, from left to right,
what hangs below a contracted node of value `v` in the subtree `c`: the root of `c` is merged into
the node above it if it has the same value, and otherwise it is the top of a new node. -/
def children (v : ℕ) : BinaryTree ℕ → List OTree
  | .nil => []
  | .node w l r => if w = v then children v l ++ children v r else
      [.node (children w l ++ children w r)]

/-- The ordered tree that is left when every edge that joins two equal values is contracted. The
empty tree gives nothing. -/
def contract : BinaryTree ℕ → Option OTree
  | .nil => none
  | .node v l r => some (.node (children v l ++ children v r))

/-! ### The depth sequence -/

mutual
/-- The Euler tour of a tree with `n` nodes has length `2n - 1`. -/
theorem length_euler (d : ℕ) : ∀ T : OTree, (euler d T).length + 1 = 2 * size T
  | .node ts => by
    have := length_eulerL d ts
    simp only [euler, size, List.length_cons]; omega
theorem length_eulerL (d : ℕ) : ∀ ts : List OTree, (eulerL d ts).length = 2 * sizeL ts
  | [] => rfl
  | t :: ts => by
    have h1 := length_euler (d + 1) t
    have h2 := length_eulerL d ts
    simp only [eulerL, sizeL, List.length_append, List.length_cons]; omega
end

mutual
theorem le_of_mem_euler {d : ℕ} : ∀ {T : OTree} {x : ℕ}, x ∈ euler d T → d ≤ x
  | .node ts, x, h => by
    rw [euler, List.mem_cons] at h
    rcases h with rfl | h
    exacts [le_rfl, le_of_mem_eulerL h]
theorem le_of_mem_eulerL {d : ℕ} : ∀ {ts : List OTree} {x : ℕ}, x ∈ eulerL d ts → d ≤ x
  | [], x, h => by simp [eulerL] at h
  | t :: ts, x, h => by
    rw [eulerL, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    exacts [(Nat.le_succ d).trans (le_of_mem_euler h), le_rfl, le_of_mem_eulerL h]
end

mutual
/-- The Cartesian tree of the depth sequence as the paper describes it: the visits to the root form
a chain of right children. -/
def cart (d : ℕ) : OTree → BinaryTree ℕ
  | .node ts => .node d .nil (cartL d ts)
/-- The chain below the first visit; the tour of each child hangs to the left of the next visit. -/
def cartL (d : ℕ) : List OTree → BinaryTree ℕ
  | [] => .nil
  | t :: ts => .node d (cart (d + 1) t) (cartL d ts)
end

mutual
theorem inorder_cart (d : ℕ) : ∀ T : OTree, inorder (cart d T) = euler d T
  | .node ts => by rw [cart, inorder, inorder_cartL d ts, euler]; rfl
theorem inorder_cartL (d : ℕ) : ∀ ts : List OTree, inorder (cartL d ts) = eulerL d ts
  | [] => rfl
  | t :: ts => by rw [cartL, inorder, inorder_cart (d + 1) t, inorder_cartL d ts, eulerL]
end

mutual
theorem minAtRoot_cart (d : ℕ) : ∀ T : OTree, MinAtRoot (cart d T)
  | .node ts => by
    rw [cart, MinAtRoot]
    refine ⟨fun x h => by simp [inorder] at h, fun x h => ?_, trivial, minAtRoot_cartL d ts⟩
    rw [inorder_cartL] at h; exact le_of_mem_eulerL h
theorem minAtRoot_cartL (d : ℕ) : ∀ ts : List OTree, MinAtRoot (cartL d ts)
  | [] => trivial
  | t :: ts => by
    rw [cartL, MinAtRoot]
    refine ⟨fun x h => ?_, fun x h => ?_, minAtRoot_cart (d + 1) t, minAtRoot_cartL d ts⟩
    · rw [inorder_cart] at h; exact le_of_mem_euler h
    · rw [inorder_cartL] at h; exact le_of_mem_eulerL h
end

theorem isCartesian_cart (d : ℕ) (T : OTree) : IsCartesian (cart d T) (euler d T) :=
  ⟨inorder_cart d T, minAtRoot_cart d T⟩

mutual
theorem children_cart (d : ℕ) : ∀ T : OTree, children d (cart (d + 1) T) = [T]
  | .node ts => by
    rw [cart, children, ite_eq_right (Nat.succ_ne_self d), children, List.nil_append,
      children_cartL (d + 1) ts]
theorem children_cartL (d : ℕ) : ∀ ts : List OTree, children d (cartL d ts) = ts
  | [] => rfl
  | t :: ts => by
    rw [cartL, children, ite_eq_left rfl, children_cart d t, children_cartL d ts]; rfl
end

theorem contract_cart (d : ℕ) (T : OTree) : contract (cart d T) = some T := by
  obtain ⟨ts⟩ := T
  rw [cart, contract, children, List.nil_append, children_cartL]

/-! ### Uniqueness -/

/-- The split of a list at the first occurrence of an entry is unique. -/
lemma append_cons_inj {v : ℕ} : ∀ {a a' b b' : List ℕ}, v ∉ a → v ∉ a' →
    a ++ v :: b = a' ++ v :: b' → a = a' ∧ b = b'
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], y :: a', _, _, _, h', h => absurd (List.cons.inj h).1 fun e => h' (e ▸ List.mem_cons_self)
  | x :: a, [], _, _, h', _, h =>
    absurd (List.cons.inj h).1 fun e => h' (e ▸ List.mem_cons_self)
  | x :: a, y :: a', b, b', h1, h2, h => by
    rw [List.cons_append, List.cons_append, List.cons.injEq] at h
    have h3 := append_cons_inj (fun h => h1 (List.mem_cons_of_mem _ h))
      (fun h => h2 (List.mem_cons_of_mem _ h)) h.2
    exact ⟨by rw [h.1, h3.1], h3.2⟩

lemma root_le {v : ℕ} {l r : BinaryTree ℕ} (h : MinAtRoot (.node v l r)) {x : ℕ}
    (hx : x ∈ inorder (.node v l r)) : v ≤ x := by
  rw [inorder, List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  exacts [(h.1 x hx).le, le_rfl, h.2.1 x hx]

/-- A sequence has at most one Cartesian tree. -/
theorem IsCartesian.unique : ∀ {c c' : BinaryTree ℕ} {D : List ℕ},
    IsCartesian c D → IsCartesian c' D → c = c'
  | .nil, .nil, _, _, _ => rfl
  | .nil, .node v l r, _, h, h' => by
    have := h.1.trans h'.1.symm; simp [inorder] at this
  | .node v l r, .nil, _, h, h' => by
    have := h.1.trans h'.1.symm; simp [inorder] at this
  | .node v l r, .node v' l' r', _, h, h' => by
    have e := h.1.trans h'.1.symm
    have hv : v = v' := by
      apply le_antisymm
      · exact root_le h.2 (e ▸ by simp [inorder])
      · exact root_le h'.2 (e ▸ by simp [inorder])
    subst hv
    obtain ⟨e1, e2⟩ := append_cons_inj (fun hm => lt_irrefl _ (h.2.1 _ hm))
      (fun hm => lt_irrefl _ (h'.2.1 _ hm)) e
    rw [IsCartesian.unique (c := l) (c' := l') ⟨e1, h.2.2.2.1⟩ ⟨rfl, h'.2.2.2.1⟩,
      IsCartesian.unique (c := r) (c' := r') ⟨e2, h.2.2.2.2⟩ ⟨rfl, h'.2.2.2.2⟩]

/-- Proposition A.2, except for the time bound. Let `T` be a rooted ordered tree and `D` the depth
sequence of its Euler tour. Contracting every edge of the Cartesian tree of `D` that joins two equal
values gives `T`. -/
theorem contract_cartesian (T : OTree) {c : BinaryTree ℕ} (h : IsCartesian c (euler 0 T)) :
    contract c = some T := by
  rw [h.unique (isCartesian_cart 0 T), contract_cart]

/-- The depth sequence of the Euler tour determines the tree. -/
theorem euler_injective : Function.Injective (euler 0) := fun T T' h => by
  have h1 := contract_cartesian T' (h ▸ isCartesian_cart 0 T)
  rw [contract_cart] at h1
  exact Option.some.inj h1

/-! ### The number of contracted edges -/

/-- `1` if the tree `c` hangs on a node of value `v` by an edge that joins two equal values. -/
def equalEdge (v : ℕ) : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node w _ _ => if w = v then 1 else 0

/-- The number of edges that join two equal values. -/
def equalEdges : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node v l r => equalEdge v l + equalEdge v r + equalEdges l + equalEdges r

lemma sizeL_append (a b : List OTree) : sizeL (a ++ b) = sizeL a + sizeL b := by
  induction a with
  | nil => simp [sizeL]
  | cons t a ih => rw [List.cons_append, sizeL, sizeL, ih, add_assoc]

lemma sizeL_children (v : ℕ) (c : BinaryTree ℕ) :
    sizeL (children v c) + equalEdge v c + equalEdges c = c.numNodes := by
  induction c generalizing v with
  | nil => rfl
  | node w l r hl hr =>
    have h1 := hl w
    have h2 := hr w
    rw [children, equalEdge, equalEdges, BinaryTree.numNodes]
    split_ifs with h
    · subst h; rw [sizeL_append]; omega
    · rw [sizeL, sizeL, size, sizeL_append]; omega

/-- `contract` removes one node for each edge that joins two equal values, and no other node. -/
theorem size_contract {c : BinaryTree ℕ} {T : OTree} (h : contract c = some T) :
    size T + equalEdges c = c.numNodes := by
  cases c with
  | nil => simp [contract] at h
  | node v l r =>
    have h1 := sizeL_children v l
    have h2 := sizeL_children v r
    obtain rfl := Option.some.inj h
    rw [size, sizeL_append, equalEdges, BinaryTree.numNodes]; omega

end EntropyStratified
