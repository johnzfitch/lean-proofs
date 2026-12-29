/-
"Entropy-Stratified Filesystem Reconstruction", Section 2.1 and Appendix A.1: placements, the
reference graph, rigid components, Lemma A.1 on path independence, and Theorem 2.4, by which the
placements that satisfy every label form the product of the sets of admissible anchor positions.

A reversible label is a bijection of a space `X` of conceivable positions, and the nodes of the
target tree are a subset `N` of `X`. A result that is not a node is simply not in `N`. For example,
let `X` be the free group on the names, and place each file at the directory that holds it. Then the
reference `sub/x.h` multiplies a position by `sub`, and leaving a directory that is known to have
the name `s` multiplies it by `s⁻¹` (`relPath`). On directories, which are the words without
inverses, this is the usual resolution of paths (`relPath_down_iff`, `relPath_up_iff`).
-/
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.SetTheory.Cardinal.Finite

namespace EntropyStratified

/-! ### Definitions 2.1 to 2.3 -/

/-- Definition 2.1: without constraints there are `|Nodes|^N` placements of `N` files. -/
theorem card_placements_all (F X : Type*) [Finite F] (N : Set X) :
    Nat.card (F → N) = Nat.card N ^ Nat.card F := by
  have := Fintype.ofFinite F
  rw [Nat.card_fun]

/-- Definition 2.2, the reference graph: `(i, r, j) ∈ edge` says that file `i` references file `j`
via the relative path `r`. The label is a bijection of the space `X` of positions, which is the
reversibility of Definition 2.3: it fixes the position of either endpoint given the other. -/
structure RefGraph (F X : Type*) where
  edge : Set (F × Equiv.Perm X × F)

variable {F X : Type*}

/-- `G.Walk a b σ`: there is a path from `a` to `b`, with edge directions ignored, whose composed
relative path is `σ`. An edge that is traversed backwards contributes the inverse of its label. -/
inductive RefGraph.Walk (G : RefGraph F X) (a : F) : F → Equiv.Perm X → Prop
  | nil : G.Walk a a 1
  | fwd {i j : F} {σ r : Equiv.Perm X} : G.Walk a i σ → (i, r, j) ∈ G.edge → G.Walk a j (r * σ)
  | bwd {i j : F} {σ r : Equiv.Perm X} : G.Walk a i σ → (j, r, i) ∈ G.edge → G.Walk a j (r⁻¹ * σ)

variable {G : RefGraph F X}

lemma RefGraph.Walk.trans {a b c : F} {σ τ : Equiv.Perm X} (h1 : G.Walk a b σ)
    (h2 : G.Walk b c τ) : G.Walk a c (τ * σ) := by
  induction h2 with
  | nil => rwa [one_mul]
  | fwd _ he ih => rw [mul_assoc]; exact ih.fwd he
  | bwd _ he ih => rw [mul_assoc]; exact ih.bwd he

lemma RefGraph.Walk.symm {a b : F} {σ : Equiv.Perm X} (h : G.Walk a b σ) : G.Walk b a σ⁻¹ := by
  induction h with
  | nil => rw [inv_one]; exact .nil
  | fwd _ he ih =>
    have := (Walk.nil.bwd he).trans ih
    rwa [mul_one, ← mul_inv_rev] at this
  | bwd _ he ih =>
    have := (Walk.nil.fwd he).trans ih
    rw [mul_one] at this
    rwa [mul_inv_rev, inv_inv]

/-- Two files are connected when there is a path between them, with edge directions ignored. -/
def RefGraph.conn (G : RefGraph F X) : Setoid F where
  r a b := ∃ σ, G.Walk a b σ
  iseqv := ⟨fun _ => ⟨1, .nil⟩, fun ⟨_, h⟩ => ⟨_, h.symm⟩, fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩⟩

/-- The connected components `C_1, …, C_K`. -/
def RefGraph.Comp (G : RefGraph F X) : Type _ := Quotient G.conn

/-- The component of a file. -/
def RefGraph.comp (G : RefGraph F X) (f : F) : G.Comp := Quotient.mk G.conn f

/-- Definition 2.3: a component is rigid when, for any two of its files, the composed relative path
is the same along every path from one to the other. (Reversibility is part of `RefGraph`.) -/
def RefGraph.Rigid (G : RefGraph F X) (c : G.Comp) : Prop :=
  ∀ a b, G.comp a = c → G.comp b = c → ∀ σ τ, G.Walk a b σ → G.Walk a b τ → σ = τ

/-- The placements `𝒫_G` that satisfy every label: each file is placed at a node, and a label takes
the position of its source to the position of its target. -/
def RefGraph.Satisfies (G : RefGraph F X) (N : Set X) (π : F → X) : Prop :=
  (∀ f, π f ∈ N) ∧ ∀ i r j, (i, r, j) ∈ G.edge → r (π i) = π j

/-- `Pos(C)` for the component of the anchor file `f₀`: the positions of the anchor from which every
file of the component resolves to a node. -/
def RefGraph.Pos (G : RefGraph F X) (N : Set X) (f₀ : F) : Set X :=
  {p | ∀ f σ, G.Walk f₀ f σ → σ p ∈ N}

open RefGraph

lemma comp_eq_iff {a b : F} : G.comp a = G.comp b ↔ ∃ σ, G.Walk a b σ := Quotient.eq

/-- There are at most as many components as files, `K ≤ N`. -/
lemma card_comp_le [Finite F] (G : RefGraph F X) : Nat.card G.Comp ≤ Nat.card F :=
  Nat.card_le_card_of_surjective G.comp Quotient.mk_surjective

/-- An anchor can be chosen in every component. -/
lemma exists_anchors (G : RefGraph F X) : ∃ anchor : G.Comp → F, ∀ c, G.comp (anchor c) = c :=
  (Quotient.mk_surjective (s := G.conn)).hasRightInverse

/-- In a rigid component it is enough that every file resolves to a node along some path. -/
lemma mem_Pos_iff {f₀ : F} (h : G.Rigid (G.comp f₀)) {N : Set X} {p : X} :
    p ∈ G.Pos N f₀ ↔ ∀ f, G.comp f = G.comp f₀ → ∃ σ, G.Walk f₀ f σ ∧ σ p ∈ N := by
  constructor
  · intro hp f hf
    obtain ⟨σ, hσ⟩ := comp_eq_iff.1 hf.symm
    exact ⟨σ, hσ, hp f σ hσ⟩
  · intro hp f σ hσ
    have hf : G.comp f = G.comp f₀ := (comp_eq_iff.2 ⟨σ, hσ⟩).symm
    obtain ⟨τ, hτ, hN⟩ := hp f hf
    rwa [h f₀ f rfl hf σ τ hσ hτ]

/-- An isolated file is a rigid component of size one. -/
theorem rigid_of_isolated {f : F} (h : ∀ r j, (f, r, j) ∉ G.edge ∧ (j, r, f) ∉ G.edge) :
    G.Rigid (G.comp f) ∧ ∀ g, G.comp g = G.comp f → g = f := by
  have key : ∀ b σ, G.Walk f b σ → b = f ∧ σ = 1 := by
    intro b σ hw
    induction hw with
    | nil => exact ⟨rfl, rfl⟩
    | fwd _ he ih => obtain ⟨rfl, -⟩ := ih; exact absurd he (h _ _).1
    | bwd _ he ih => obtain ⟨rfl, -⟩ := ih; exact absurd he (h _ _).2
  have key2 : ∀ g, G.comp g = G.comp f → g = f := fun g hg => by
    obtain ⟨σ, hσ⟩ := comp_eq_iff.1 hg.symm
    exact (key g σ hσ).1
  refine ⟨fun a b ha hb σ τ hσ hτ => ?_, key2⟩
  obtain rfl := key2 a ha
  rw [(key b σ hσ).2, (key b τ hτ).2]

/-! ### Lemma A.1 -/

/-- Lemma A.1, path independence. If the composed relative path of every cycle at `f₀` is the
identity, then any two paths from `f₀` to `f` have the same composed relative path, so they give
the same position of `f` for every position `p` of `f₀`. -/
theorem path_independence {f₀ : F} (h : ∀ σ, G.Walk f₀ f₀ σ → σ = 1) {f : F}
    {σ τ : Equiv.Perm X} (hσ : G.Walk f₀ f σ) (hτ : G.Walk f₀ f τ) : ∀ p, σ p = τ p := by
  have := h _ (hσ.trans hτ.symm)
  rw [inv_mul_eq_one.1 this]
  exact fun _ => rfl

/-- The two forms of consistency, Definition 2.3 and Lemma A.1, agree: a component is rigid exactly
when the composed relative path of every cycle in it is the identity. One base point is enough. -/
theorem rigid_iff_cycles (f₀ : F) :
    G.Rigid (G.comp f₀) ↔ ∀ σ, G.Walk f₀ f₀ σ → σ = 1 := by
  constructor
  · exact fun h σ hσ => h f₀ f₀ rfl rfl σ 1 hσ .nil
  · intro h a b ha _ σ τ hσ hτ
    obtain ⟨ρ, hρ⟩ := comp_eq_iff.1 ha.symm
    have := Equiv.ext (path_independence h (hρ.trans hσ) (hρ.trans hτ))
    exact mul_right_cancel this

/-! ### Theorem 2.4 -/

/-- A placement that satisfies the labels takes the end of every path to where the composed
relative path says, so within a component it is determined by the position of one file. -/
theorem satisfies_apply_walk {N : Set X} {π : F → X} (hπ : G.Satisfies N π) {a b : F}
    {σ : Equiv.Perm X} (h : G.Walk a b σ) : π b = σ (π a) := by
  induction h with
  | nil => rfl
  | fwd _ he ih => rw [Equiv.Perm.mul_apply, ← ih, hπ.2 _ _ _ he]
  | bwd _ he ih => rw [Equiv.Perm.mul_apply, ← ih, ← hπ.2 _ _ _ he]; simp

/-- The map of Theorem 2.4: a placement that satisfies the labels is sent to the positions of the
anchors, one for each component. -/
def anchorPositions (N : Set X) (anchor : G.Comp → F) (π : {π : F → X // G.Satisfies N π})
    (c : G.Comp) : G.Pos N (anchor c) :=
  ⟨π.1 (anchor c), fun f σ h => by rw [← satisfies_apply_walk π.2 h]; exact π.2.1 f⟩

/-- Theorem 2.4, dimensionality reduction. If every connected component is rigid, and one anchor is
chosen in each component, then `𝒫_G ≅ ∏_k Pos(C_k)`, and the isomorphism is evaluation at the
anchors. -/
theorem placements_bijective (hG : ∀ c, G.Rigid c) (N : Set X) {anchor : G.Comp → F}
    (ha : ∀ c, G.comp (anchor c) = c) :
    Function.Bijective (anchorPositions (G := G) N anchor) := by
  constructor
  · intro π π' h
    apply Subtype.ext
    funext f
    obtain ⟨σ, hσ⟩ := comp_eq_iff.1 (ha (G.comp f))
    have h1 : π.1 (anchor (G.comp f)) = π'.1 (anchor (G.comp f)) :=
      congrArg Subtype.val (congrFun h (G.comp f))
    rw [satisfies_apply_walk π.2 hσ, satisfies_apply_walk π'.2 hσ, h1]
  · intro p
    have hw : ∀ f, ∃ σ, G.Walk (anchor (G.comp f)) f σ := fun f => comp_eq_iff.1 (ha (G.comp f))
    choose s hs using hw
    have hedge : ∀ i r j, (i, r, j) ∈ G.edge →
        r (s i (p (G.comp i)).1) = s j (p (G.comp j)).1 := by
      intro i r j he
      have hij : G.comp i = G.comp j := comp_eq_iff.2 ⟨_, Walk.nil.fwd he⟩
      have h1 := (hs i).fwd he
      have h2 := hs j
      rw [← hij] at h2 ⊢
      have h3 := hG (G.comp i) (anchor (G.comp i)) j (ha _) hij.symm _ _ h1 h2
      rw [← h3]; rfl
    refine ⟨⟨fun f => s f (p (G.comp f)).1, fun f => (p (G.comp f)).2 f _ (hs f), hedge⟩, ?_⟩
    funext c
    apply Subtype.ext
    have h1 := hs (anchor c)
    change s (anchor c) (p (G.comp (anchor c))).1 = (p c).1
    generalize hc : G.comp (anchor c) = c' at h1 ⊢
    obtain rfl : c' = c := hc.symm.trans (ha c)
    rw [hG c' (anchor c') (anchor c') hc hc _ _ h1 .nil]; rfl

/-- Theorem 2.4 in numbers, result (1) of the abstract. With `K` components, the number of
placements that satisfy the labels is `∏_k |Pos(C_k)|`, which is at most `|Nodes|^K`. -/
theorem card_placements [Fintype G.Comp] (hG : ∀ c, G.Rigid c) (N : Set X) [Finite N]
    {anchor : G.Comp → F} (ha : ∀ c, G.comp (anchor c) = c) :
    Nat.card {π : F → X // G.Satisfies N π} = ∏ c, Nat.card (G.Pos N (anchor c)) ∧
      ∏ c, Nat.card (G.Pos N (anchor c)) ≤ Nat.card N ^ Fintype.card G.Comp := by
  constructor
  · rw [Nat.card_congr (Equiv.ofBijective _ (placements_bijective hG N ha)), Nat.card_pi]
  · refine (Finset.prod_le_pow_card _ _ (Nat.card N) fun c _ => ?_).trans_eq (by simp)
    exact Nat.card_mono (Set.toFinite N) fun p hp => hp (anchor c) 1 .nil

/-! ### Labels that are paths -/

section paths

variable {Name : Type*}

/-- The relative path `g` as a label: positions are reduced words in the names and their inverses,
and following the path multiplies the position by `g`. A name goes down into the directory of that
name, and `s⁻¹` is `..` out of a directory that is known to have the name `s`. -/
def relPath (g : FreeGroup Name) : Equiv.Perm (FreeGroup Name) := Equiv.mulRight g

/-- Following `g` and then `h` is following the path `g h`. -/
lemma relPath_mul (g h : FreeGroup Name) : relPath h * relPath g = relPath (g * h) := by
  ext p; simp [relPath, mul_assoc]

/-- Two composed relative paths are the same label exactly when they are the same path. -/
lemma relPath_injective : Function.Injective (relPath (Name := Name)) := fun g h e => by
  simpa [relPath] using congrArg (fun σ => σ 1) e

/-- The directory that is reached from the root by the names in `p`, as a position. -/
def word (p : List Name) : FreeGroup Name := FreeGroup.mk (p.map (·, true))

lemma word_append (p q : List Name) : word (p ++ q) = word p * word q := by
  simp [word]

/-- Different directories are different positions. -/
lemma word_injective : Function.Injective (word (Name := Name)) := by
  classical
  have h : ∀ p : List Name, (word p).toWord = p.map (·, true) := fun p =>
    FreeGroup.IsReduced.reduce_eq
      (List.pairwise_map.2 (List.pairwise_of_forall fun _ _ _ => rfl)).isChain
  intro p q e
  have := congrArg FreeGroup.toWord e
  rw [h, h] at this
  exact List.map_injective_iff.2 (fun a b hab => (Prod.ext_iff.1 hab).1) this

/-- The reference `w/f` leads from a file in the directory `p` to a file in the directory `p/w`. -/
theorem relPath_down_iff (w p q : List Name) :
    relPath (word w) (word p) = word q ↔ q = p ++ w := by
  change word p * word w = word q ↔ _
  rw [← word_append, word_injective.eq_iff, eq_comm]

/-- Leaving directories with the known names `u` leads from the directory `q/u` to `q`. -/
theorem relPath_up_iff (u p q : List Name) :
    relPath (word u)⁻¹ (word p) = word q ↔ p = q ++ u := by
  change word p * (word u)⁻¹ = word q ↔ _
  rw [mul_inv_eq_iff_eq_mul, ← word_append, word_injective.eq_iff]

/-- The hypothesis of Theorem 2.4 is met by the labels of a real tree: if every label is the
relative path between the original positions `g` of its endpoints, every component is rigid. -/
theorem rigid_of_original {G : RefGraph F (FreeGroup Name)} (g : F → FreeGroup Name)
    (h : ∀ i r j, (i, r, j) ∈ G.edge → r = relPath ((g i)⁻¹ * g j)) (c : G.Comp) : G.Rigid c := by
  have key : ∀ a b σ, G.Walk a b σ → σ = relPath ((g a)⁻¹ * g b) := by
    intro a b σ hw
    induction hw with
    | nil => ext p; simp [relPath]
    | fwd _ he ih => rw [ih, h _ _ _ he, relPath_mul, mul_assoc, mul_inv_cancel_left]
    | bwd _ he ih =>
      rw [ih, h _ _ _ he, inv_mul_eq_iff_eq_mul, relPath_mul, mul_assoc, mul_inv_cancel_left]
  intro a b _ _ σ τ hσ hτ
  rw [key a b σ hσ, key a b τ hτ]

/-- The reference `../w/f` when the name of the directory it leaves is not known. The position of a
file is the list of names from the root to its directory. -/
def resolveUp (w p : List Name) : List Name := p.dropLast ++ w

/-- Such a label is not reversible: two directories with the same parent give the same result. -/
theorem resolveUp_not_injective {a b : Name} (hab : a ≠ b) (w : List Name) :
    ¬ Function.Injective (resolveUp w) := fun h => by
  have : [a] = [b] := h rfl
  exact hab (List.singleton_injective this)

/-- The position of the target gives the parent of the directory that holds the source, and nothing
more. (The parent of the root is the root.) -/
theorem resolveUp_eq_iff (w p q : List Name) :
    resolveUp w p = resolveUp w q ↔ p.dropLast = q.dropLast := by
  rw [resolveUp, resolveUp, List.append_left_inj]

end paths

end EntropyStratified
