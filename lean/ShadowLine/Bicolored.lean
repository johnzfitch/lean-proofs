/-
"The Shadow Line", Definition 8.1 and Lemma 8.1 (Adachi): bicolored paths on a Kähler graph.

A Kähler graph is a vertex set with two graphs, the principal graph `P` and the auxiliary graph
`A`, that have no common edge, and a `(p,q)`-bicolored path has `p, q ≥ 1`. The lemma says that the
reverse of a bicolored path is not a bicolored path. Here the two conditions are not part of the
definitions but hypotheses of the lemma (`reverse_not_bicolored`). Each of them is needed
(`reverse_false_common_edge`, `reverse_false_one_color`), and with disjoint edge sets the cases
`p = 0` and `q = 0` are the only exceptions (`reverse_bicolored_iff`). The first step of the
reversed path is the last auxiliary step. So if the reversed path were bicolored, it would have no
principal step, but its last step is principal.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod

namespace ShadowLine

variable {V : Type*}

/-- **Definition 8.1**: two graphs on the same vertices, the principal graph and the auxiliary
graph. The condition that they have no common edge is a hypothesis of `reverse_not_bicolored` and
`reverse_bicolored_iff`. -/
structure KahlerGraph (V : Type*) where
  /-- The principal graph. -/
  principal : SimpleGraph V
  /-- The auxiliary graph. -/
  auxiliary : SimpleGraph V

/-- **Definition 8.1**: the vertices `v 0, …, v n` form a `(p,q)`-bicolored path: `n = p + q`, the
first `p` steps are edges of the principal graph and the following `q` steps are edges of the
auxiliary graph. The condition `p, q ≥ 1` is a hypothesis of `reverse_not_bicolored`. -/
def KahlerGraph.IsBicolored (G : KahlerGraph V) (p q : ℕ) {n : ℕ} (v : Fin (n + 1) → V) : Prop :=
  p + q = n ∧ ∀ i : Fin n, if (i : ℕ) < p then G.principal.Adj (v i.castSucc) (v i.succ)
    else G.auxiliary.Adj (v i.castSucc) (v i.succ)

/-- The path traversed in reverse. -/
def reversePath {n : ℕ} (v : Fin (n + 1) → V) : Fin (n + 1) → V := v ∘ Fin.rev

/-- The step `i` of the reversed path is the step `n - 1 - i` of the path, in the other
direction. -/
lemma reversePath_step (S : SimpleGraph V) {n : ℕ} (v : Fin (n + 1) → V) (i : Fin n) :
    S.Adj (reversePath v i.castSucc) (reversePath v i.succ) ↔
      S.Adj (v i.rev.castSucc) (v i.rev.succ) := by
  rw [reversePath, Function.comp_apply, Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ,
    SimpleGraph.adj_comm]

/-- **Lemma 8.1** (irreversibility of bicolored paths), with the conditions of Definition 8.1 as
hypotheses: no edge belongs to both graphs, and the path has at least one step of each kind. Then
the reversed path is not a `(p',q')`-bicolored path for any `p'` and `q'`. -/
theorem reverse_not_bicolored {G : KahlerGraph V} (hd : Disjoint G.principal G.auxiliary)
    {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {v : Fin (n + 1) → V} (h : G.IsBicolored p q v)
    (p' q' : ℕ) : ¬ G.IsBicolored p' q' (reversePath v) := by
  have hne : ∀ {a b : V}, G.principal.Adj a b → ¬ G.auxiliary.Adj a b := fun h1 h2 =>
    (disjoint_iff_inf_le.1 hd) (show (G.principal ⊓ G.auxiliary).Adj _ _ from ⟨h1, h2⟩)
  rintro ⟨h1, h2⟩
  obtain ⟨h3, h4⟩ := h
  have hn : 0 < n := by omega
  -- the first step of the reversed path
  have a1 := h2 ⟨0, hn⟩
  have a2 := h4 (Fin.rev ⟨0, hn⟩)
  have e1 : ¬ ((Fin.rev ⟨0, hn⟩ : Fin n) : ℕ) < p := by simp only [Fin.val_rev]; omega
  rw [ite_eq_right e1] at a2
  simp only [reversePath_step] at a1
  -- the last step of the reversed path
  have b1 := h2 (Fin.rev ⟨0, hn⟩)
  have b2 := h4 ⟨0, hn⟩
  rw [ite_eq_left (by exact hp)] at b2
  simp only [reversePath_step, Fin.rev_rev] at b1
  by_cases hp' : p' = 0
  · rw [ite_eq_right (by omega)] at b1
    exact hne b2 b1
  · rw [ite_eq_left (by omega : 0 < p')] at a1
    exact hne a1 a2

/-- With disjoint edge sets the reverse of a `(p,q)`-bicolored path is a bicolored path exactly if
all steps have the same colour. -/
theorem reverse_bicolored_iff {G : KahlerGraph V} (hd : Disjoint G.principal G.auxiliary)
    {p q n : ℕ} {v : Fin (n + 1) → V} (h : G.IsBicolored p q v) :
    (∃ p' q', G.IsBicolored p' q' (reversePath v)) ↔ p = 0 ∨ q = 0 := by
  constructor
  · rintro ⟨p', q', h'⟩
    by_contra! hn
    exact reverse_not_bicolored hd (by omega) (by omega) h p' q' h'
  · rintro hpq
    refine ⟨p, q, h.1, fun i => ?_⟩
    simp only [reversePath_step]
    have h1 := h.2 i.rev
    have h2 := i.2
    have h3 := i.rev.2
    have h4 := h.1
    rcases hpq with rfl | rfl
    · rw [ite_eq_right (by omega)] at h1 ⊢
      exact h1
    · rw [ite_eq_left (by omega)] at h1 ⊢
      exact h1

/-- Lemma 8.1 would be false if an edge could belong to both graphs: on two vertices, with the same
edge in the two graphs, the `(1,1)`-bicolored path `0, 1, 0` is its own reverse. -/
theorem reverse_false_common_edge : ∃ (G : KahlerGraph (Fin 2)) (v : Fin 3 → Fin 2),
    G.IsBicolored 1 1 v ∧ G.IsBicolored 1 1 (reversePath v) := by
  refine ⟨⟨⊤, ⊤⟩, ![0, 1, 0], ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;> decide

/-- Lemma 8.1 would be false for `q = 0` and for `p = 0`, for every Kähler graph: a path with steps
of one colour can be reversed. -/
theorem reverse_false_one_color {G : KahlerGraph V} {n : ℕ} {v : Fin (n + 1) → V} :
    (G.IsBicolored n 0 v → G.IsBicolored n 0 (reversePath v)) ∧
      (G.IsBicolored 0 n v → G.IsBicolored 0 n (reversePath v)) := by
  refine ⟨fun h => ⟨h.1, fun i => ?_⟩, fun h => ⟨h.1, fun i => ?_⟩⟩
  · have h1 := h.2 i.rev
    rw [ite_eq_left i.rev.2] at h1
    rw [ite_eq_left i.2, reversePath_step]
    exact h1
  · have h1 := h.2 i.rev
    rw [ite_eq_right (Nat.not_lt_zero _)] at h1
    rw [ite_eq_right (Nat.not_lt_zero _), reversePath_step]
    exact h1

/-! ### Cartesian products -/

/-- The Kähler graph on `V × W` whose principal edges are the edges of `S` in the first coordinate
and whose auxiliary edges are the edges of `T` in the second coordinate, an example for
Definition 8.1. -/
def productGraph {W : Type*} (S : SimpleGraph V) (T : SimpleGraph W) : KahlerGraph (V × W) :=
  ⟨S □ ⊥, ⊥ □ T⟩

/-- In a Cartesian product no edge belongs to both graphs, so Lemma 8.1 holds for all paths with at
least one step of each kind. -/
theorem reverse_not_bicolored_product {W : Type*} (S : SimpleGraph V) (T : SimpleGraph W)
    {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {v : Fin (n + 1) → V × W}
    (h : (productGraph S T).IsBicolored p q v) (p' q' : ℕ) :
    ¬ (productGraph S T).IsBicolored p' q' (reversePath v) := by
  refine reverse_not_bicolored (disjoint_iff_inf_le.2 ?_) hp hq h p' q'
  rintro ⟨a, b⟩ ⟨c, d⟩ ⟨h1, h2⟩
  simp only [productGraph, SimpleGraph.boxProd_adj, SimpleGraph.bot_adj, false_and, or_false,
    false_or] at h1 h2
  exact h1.1.ne h2.2

/-- Such paths exist: on the product of two edges the vertices `(0,0), (1,0), (1,1)` form a
`(1,1)`-bicolored path. -/
theorem exists_bicolored : KahlerGraph.IsBicolored
    (productGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) 1 1
      ![(0, 0), (1, 0), (1, 1)] := by
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i <;> simp [productGraph]

end ShadowLine
