/-
"The Householder Seam is the Self-Cup of the Tautological Class", Sections 3 and 9: the Čech
cohomology groups `H¹(X; A)` and `H²(X; A)` with locally constant coefficients.

A class is given by a cocycle on some open cover. Two cocycles give the same class if they differ by
a coboundary on a common refinement of their covers, so the groups are the direct limits over all
open covers. The file defines the groups, the pull-back along a continuous map, the reduction
`H¹(X; ℤ/4) → H¹(X; ℤ/2)`, the cup square `H1.sq : H¹(X; ℤ/2) → H²(X; ℤ/2)` and the connecting map
`H1.bock` of `ℤ/2 → ℤ/4 → ℤ/2`, and proves `β(x) = x ⌣ x` (`H1.bock_eq_sq`) and that
`x ⌣ x = 0` iff `x` lifts to `H¹(X; ℤ/4)` (`H1.sq_eq_zero_iff`, Theorem 9.1(2) for spaces).

The index sets of the covers live in the universe of `X`. This is no restriction, because every
cover of `X` has a refinement indexed by the points of `X`.
-/
import HouseholderSeam.Cech
import Mathlib.Topology.ContinuousMap.Basic

namespace HouseholderSeam

open Set Topology

universe u v

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Type v} [AddCommGroup A] [TopologicalSpace A]

/-! ### Change of the refinement map -/

section Refine

variable [IsTopologicalAddGroup A] {I J : Type*} {U : I → Set X} {W : J → Set X} {r s : J → I}

/-- Two refinement maps give cohomologous restrictions of a cocycle of degree one. -/
lemma IsCocycle1.refine_sub {c : I → I → X → A} (hc : IsCocycle1 U c) (hr : ∀ k, W k ⊆ U (r k))
    (hs : ∀ k, W k ⊆ U (s k)) : IsCob1 W fun i j x => c (r i) (r j) x - c (s i) (s j) x := by
  refine ⟨fun i x => -c (r i) (s i) x, fun i =>
    ((hc.cont _ _).mono fun x hx => ⟨hr i hx, hs i hx⟩).neg, fun i j x hi hj => ?_⟩
  have h1 := hc.add _ _ _ x (hr i hi) (hr j hj) (hs j hj)
  have h2 := hc.add _ _ _ x (hr i hi) (hs i hi) (hs j hj)
  change -c (r j) (s j) x - -c (r i) (s i) x = c (r i) (r j) x - c (s i) (s j) x
  rw [← h1] at h2
  rw [sub_neg_eq_add, neg_add_eq_sub, sub_eq_sub_iff_add_eq_add]
  exact h2

/-- Two refinement maps give cohomologous restrictions of a cocycle of degree two. -/
lemma IsCocycle2.refine_sub {k : I → I → I → X → A} (hk : IsCocycle2 U k)
    (hr : ∀ k, W k ⊆ U (r k)) (hs : ∀ k, W k ⊆ U (s k)) :
    IsCob2 W fun i j l x => k (s i) (s j) (s l) x - k (r i) (r j) (r l) x := by
  refine ⟨fun i j x => k (r i) (s i) (s j) x - k (r i) (r j) (s j) x, fun i j => ?_,
    fun i j l x hi hj hl => ?_⟩
  · exact ((hk.cont _ _ _).mono fun x hx => ⟨⟨hr i hx.1, hs i hx.1⟩, hs j hx.2⟩).sub
      ((hk.cont _ _ _).mono fun x hx => ⟨⟨hr i hx.1, hr j hx.2⟩, hs j hx.2⟩)
  · have h1 := hk.add _ _ _ _ x (hr i hi) (hs i hi) (hs j hj) (hs l hl)
    have h2 := hk.add _ _ _ _ x (hr i hi) (hr j hj) (hs j hj) (hs l hl)
    have h3 := hk.add _ _ _ _ x (hr i hi) (hr j hj) (hr l hl) (hs l hl)
    simp only [dl]
    rw [← sub_eq_zero]
    have h4 := congrArg₂ (· - ·) (congrArg₂ (· - ·) h2 h1) h3
    simp only [sub_zero] at h4
    rw [← h4]; abel

end Refine

/-! ### Degree one -/

/-- A cocycle of degree one on some open cover of `X`. -/
structure Cocycle1 (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A]
    [TopologicalSpace A] where
  /-- the index set of the cover -/
  ι : Type u
  /-- the cover -/
  U : ι → Set X
  cover : IsCover U
  /-- the cocycle -/
  c : ι → ι → X → A
  isCocycle : IsCocycle1 U c

namespace Cocycle1

/-- Two cocycles are cohomologous if they differ by a coboundary on a common refinement. -/
def Rel (a b : Cocycle1 X A) : Prop :=
  ∃ (κ : Type u) (W : κ → Set X) (r : κ → a.ι) (s : κ → b.ι), IsCover W ∧
    (∀ k, W k ⊆ a.U (r k)) ∧ (∀ k, W k ⊆ b.U (s k)) ∧
    IsCob1 W fun i j x => a.c (r i) (r j) x - b.c (s i) (s j) x

lemma Rel.of_eq {a b : Cocycle1 X A} {κ : Type u} {W : κ → Set X} (r : κ → a.ι) (s : κ → b.ι)
    (hW : IsCover W) (hr : ∀ k, W k ⊆ a.U (r k)) (hs : ∀ k, W k ⊆ b.U (s k))
    (h : ∀ i j x, x ∈ W i → x ∈ W j → a.c (r i) (r j) x = b.c (s i) (s j) x) : Rel a b :=
  ⟨κ, W, r, s, hW, hr, hs, (isCob1_zero W).congr fun i j x hi hj => by
    rw [h i j x hi hj, sub_self]⟩

variable [IsTopologicalAddGroup A]

lemma Rel.symm {a b : Cocycle1 X A} (h : Rel a b) : Rel b a := by
  obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
  exact ⟨κ, W, s, r, hW, hs, hr, h.neg.congr fun i j x _ _ => neg_sub _ _⟩

lemma Rel.trans {a b c : Cocycle1 X A} (h : Rel a b) (h' : Rel b c) : Rel a c := by
  obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
  obtain ⟨κ', W', r', s', hW', hr', hs', h'⟩ := h'
  refine ⟨κ × κ', fun p => W p.1 ∩ W' p.2, fun p => r p.1, fun p => s' p.2, hW.inter hW',
    fun p x hx => hr _ hx.1, fun p x hx => hs' _ hx.2, ?_⟩
  have h1 := h.comp continuous_id (V := fun p : κ × κ' => W p.1 ∩ W' p.2) (r := Prod.fst)
    fun p x hx => hx.1
  have h2 := h'.comp continuous_id (V := fun p : κ × κ' => W p.1 ∩ W' p.2) (r := Prod.snd)
    fun p x hx => hx.2
  have h3 := b.isCocycle.refine_sub (W := fun p : κ × κ' => W p.1 ∩ W' p.2)
    (r := fun p => s p.1) (s := fun p => r' p.2) (fun p x hx => hs _ hx.1)
    fun p x hx => hr' _ hx.2
  refine ((h1.add h3).add h2).congr fun i j x _ _ => ?_
  simp only [id]; abel

/-- The equivalence relation "same class". -/
instance setoid (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] : Setoid (Cocycle1 X A) where
  r := Rel
  iseqv := ⟨fun a => Rel.of_eq id id a.cover (fun _ => subset_rfl) (fun _ => subset_rfl)
    fun _ _ _ _ _ => rfl, Rel.symm, Rel.trans⟩

/-- The zero cocycle on the cover by the whole space. -/
def zero (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] : Cocycle1 X A :=
  ⟨PUnit, fun _ => univ, ⟨fun _ => isOpen_univ, fun _ => ⟨⟨⟩, trivial⟩⟩, fun _ _ _ => 0,
    (isCob1_zero _).isCocycle1⟩

/-- The sum of two cocycles, on the intersections of the sets of the two covers. -/
def add (a b : Cocycle1 X A) : Cocycle1 X A where
  ι := a.ι × b.ι
  U p := a.U p.1 ∩ b.U p.2
  cover := a.cover.inter b.cover
  c p q x := a.c p.1 q.1 x + b.c p.2 q.2 x
  isCocycle :=
    { cont := fun p q => ((a.isCocycle.cont p.1 q.1).mono fun x hx => ⟨hx.1.1, hx.2.1⟩).add
        ((b.isCocycle.cont p.2 q.2).mono fun x hx => ⟨hx.1.2, hx.2.2⟩)
      add := fun i j l x hi hj hl => by
        rw [← a.isCocycle.add _ _ _ x hi.1 hj.1 hl.1, ← b.isCocycle.add _ _ _ x hi.2 hj.2 hl.2]
        abel }

/-- The negative of a cocycle. -/
def neg (a : Cocycle1 X A) : Cocycle1 X A where
  ι := a.ι
  U := a.U
  cover := a.cover
  c i j x := -a.c i j x
  isCocycle :=
    { cont := fun i j => (a.isCocycle.cont i j).neg
      add := fun i j l x hi hj hl => by rw [← a.isCocycle.add _ _ _ x hi hj hl]; abel }

lemma add_congr {a a' b b' : Cocycle1 X A} (h : Rel a a') (h' : Rel b b') :
    Rel (add a b) (add a' b') := by
  obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
  obtain ⟨κ', W', r', s', hW', hr', hs', h'⟩ := h'
  refine ⟨κ × κ', fun p => W p.1 ∩ W' p.2, fun p => (r p.1, r' p.2), fun p => (s p.1, s' p.2),
    hW.inter hW', fun p x hx => ⟨hr _ hx.1, hr' _ hx.2⟩, fun p x hx => ⟨hs _ hx.1, hs' _ hx.2⟩, ?_⟩
  have h1 := h.comp continuous_id (V := fun p : κ × κ' => W p.1 ∩ W' p.2) (r := Prod.fst)
    fun p x hx => hx.1
  have h2 := h'.comp continuous_id (V := fun p : κ × κ' => W p.1 ∩ W' p.2) (r := Prod.snd)
    fun p x hx => hx.2
  refine (h1.add h2).congr fun i j x _ _ => ?_
  simp only [id, add]; abel

lemma neg_congr {a b : Cocycle1 X A} (h : Rel a b) : Rel (neg a) (neg b) := by
  obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
  refine ⟨κ, W, r, s, hW, hr, hs, h.neg.congr fun i j x _ _ => ?_⟩
  simp only [neg]; abel

/-- Pull-back along a continuous map. -/
def map (f : C(X, Y)) (a : Cocycle1 Y A) : Cocycle1 X A where
  ι := a.ι
  U i := f ⁻¹' a.U i
  cover := a.cover.preimage f.continuous
  c i j x := a.c i j (f x)
  isCocycle := a.isCocycle.comp f.continuous (r := id) fun _ => subset_rfl

omit [IsTopologicalAddGroup A] in
lemma map_congr (f : C(X, Y)) {a b : Cocycle1 Y A} (h : Rel a b) : Rel (map f a) (map f b) := by
  obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
  exact ⟨κ, fun k => f ⁻¹' W k, r, s, hW.preimage f.continuous, fun k => preimage_mono (hr k),
    fun k => preimage_mono (hs k), h.comp f.continuous (r := id) fun _ => subset_rfl⟩

lemma rel_zero_iff {a : Cocycle1 X A} : Rel a (zero X A) ↔
    ∃ (κ : Type u) (W : κ → Set X) (r : κ → a.ι), IsCover W ∧ (∀ k, W k ⊆ a.U (r k)) ∧
      IsCob1 W fun i j => a.c (r i) (r j) := by
  constructor
  · rintro ⟨κ, W, r, s, hW, hr, -, h⟩
    exact ⟨κ, W, r, hW, hr, h.congr fun i j x _ _ => sub_zero _⟩
  · rintro ⟨κ, W, r, hW, hr, h⟩
    exact ⟨κ, W, r, fun _ => ⟨⟩, hW, hr, fun _ => subset_univ _,
      h.congr fun i j x _ _ => (sub_zero _).symm⟩

end Cocycle1

/-- The Čech cohomology group `H¹(X; A)` with locally constant coefficients. -/
def H1 (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] : Type (max (u + 1) v) := Quotient (Cocycle1.setoid X A)

namespace H1

variable [IsTopologicalAddGroup A]

/-- The class of a cocycle. -/
def mk (a : Cocycle1 X A) : H1 X A := Quotient.mk _ a

lemma mk_eq_iff {a b : Cocycle1 X A} : mk a = mk b ↔ a.Rel b := Quotient.eq

lemma ind {p : H1 X A → Prop} (h : ∀ a, p (mk a)) (x : H1 X A) : p x := Quotient.ind h x

instance : Zero (H1 X A) := ⟨mk (Cocycle1.zero X A)⟩
instance : Add (H1 X A) :=
  ⟨Quotient.map₂ Cocycle1.add fun _ _ h _ _ h' => Cocycle1.add_congr h h'⟩
instance : Neg (H1 X A) := ⟨Quotient.map Cocycle1.neg fun _ _ h => Cocycle1.neg_congr h⟩

lemma mk_add (a b : Cocycle1 X A) : mk a + mk b = mk (a.add b) := rfl
lemma mk_zero : mk (Cocycle1.zero X A) = 0 := rfl

instance : AddCommGroup (H1 X A) where
  add_assoc x y z := by
    induction x using ind with | _ a; induction y using ind with | _ b
    induction z using ind with | _ c
    exact Quotient.sound (Cocycle1.Rel.of_eq id (fun p => (p.1.1, p.1.2, p.2))
      ((a.add b).add c).cover (fun _ => subset_rfl)
      (fun _ _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩) fun _ _ _ _ _ => add_assoc _ _ _)
  zero_add x := by
    induction x using ind with | _ a
    exact Quotient.sound (Cocycle1.Rel.of_eq (fun i => (⟨⟩, i)) id a.cover
      (fun _ _ hx => ⟨trivial, hx⟩) (fun _ => subset_rfl) fun _ _ _ _ _ => zero_add _)
  add_zero x := by
    induction x using ind with | _ a
    exact Quotient.sound (Cocycle1.Rel.of_eq (fun i => (i, ⟨⟩)) id a.cover
      (fun _ _ hx => ⟨hx, trivial⟩) (fun _ => subset_rfl) fun _ _ _ _ _ => add_zero _)
  add_comm x y := by
    induction x using ind with | _ a; induction y using ind with | _ b
    exact Quotient.sound (Cocycle1.Rel.of_eq id Prod.swap (a.add b).cover (fun _ => subset_rfl)
      (fun _ _ hx => ⟨hx.2, hx.1⟩) fun _ _ _ _ _ => add_comm _ _)
  neg_add_cancel x := by
    induction x using ind with | _ a
    exact Quotient.sound (Cocycle1.Rel.of_eq (fun i => (i, i)) (fun _ => ⟨⟩) a.cover
      (fun _ _ hx => ⟨hx, hx⟩) (fun _ => subset_univ _) fun _ _ _ _ _ => neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- A class is zero iff the cocycle is a coboundary on some refinement of its cover. -/
lemma mk_eq_zero_iff {a : Cocycle1 X A} : mk a = 0 ↔
    ∃ (κ : Type u) (W : κ → Set X) (r : κ → a.ι), IsCover W ∧ (∀ k, W k ⊆ a.U (r k)) ∧
      IsCob1 W fun i j => a.c (r i) (r j) := mk_eq_iff.trans Cocycle1.rel_zero_iff

/-- The pull-back `f^* : H¹(Y; A) → H¹(X; A)`. -/
def map (f : C(X, Y)) : H1 Y A →+ H1 X A where
  toFun := Quotient.map (Cocycle1.map f) fun _ _ h => Cocycle1.map_congr f h
  map_zero' := Quotient.sound (Cocycle1.Rel.of_eq id id
    ((Cocycle1.zero Y A).map f).cover (fun _ => subset_rfl) (fun _ => subset_rfl)
    fun _ _ _ _ _ => rfl)
  map_add' x y := by
    induction x using ind with | _ a; induction y using ind with | _ b
    rfl

lemma map_mk (f : C(X, Y)) (a : Cocycle1 Y A) : map f (mk a) = mk (a.map f) := rfl

lemma map_id (x : H1 X A) : map (ContinuousMap.id X) x = x := by
  induction x using ind with | _ a; rfl

lemma map_comp (f : C(X, Y)) (g : C(Y, Z)) (x : H1 Z A) : map (g.comp f) x = map f (map g x) := by
  induction x using ind with | _ a; rfl

end H1

/-! ### Degree two -/

/-- A cocycle of degree two on some open cover of `X`. -/
structure Cocycle2 (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A]
    [TopologicalSpace A] where
  /-- the index set of the cover -/
  ι : Type u
  /-- the cover -/
  U : ι → Set X
  cover : IsCover U
  /-- the cocycle -/
  k : ι → ι → ι → X → A
  isCocycle : IsCocycle2 U k

namespace Cocycle2

/-- Two cocycles are cohomologous if they differ by a coboundary on a common refinement. -/
def Rel (a b : Cocycle2 X A) : Prop :=
  ∃ (κ : Type u) (W : κ → Set X) (r : κ → a.ι) (s : κ → b.ι), IsCover W ∧
    (∀ k, W k ⊆ a.U (r k)) ∧ (∀ k, W k ⊆ b.U (s k)) ∧
    IsCob2 W fun i j l x => a.k (r i) (r j) (r l) x - b.k (s i) (s j) (s l) x

lemma Rel.of_eq {a b : Cocycle2 X A} {κ : Type u} {W : κ → Set X} (r : κ → a.ι) (s : κ → b.ι)
    (hW : IsCover W) (hr : ∀ k, W k ⊆ a.U (r k)) (hs : ∀ k, W k ⊆ b.U (s k))
    (h : ∀ i j l x, x ∈ W i → x ∈ W j → x ∈ W l →
      a.k (r i) (r j) (r l) x = b.k (s i) (s j) (s l) x) : Rel a b :=
  ⟨κ, W, r, s, hW, hr, hs, (isCob2_zero W).congr fun i j l x hi hj hl => by
    rw [h i j l x hi hj hl, sub_self]⟩

variable [IsTopologicalAddGroup A]

lemma Rel.symm {a b : Cocycle2 X A} (h : Rel a b) : Rel b a := by
  obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
  exact ⟨κ, W, s, r, hW, hs, hr, h.neg.congr fun i j l x _ _ _ => neg_sub _ _⟩

lemma Rel.trans {a b c : Cocycle2 X A} (h : Rel a b) (h' : Rel b c) : Rel a c := by
  obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
  obtain ⟨κ', W', r', s', hW', hr', hs', h'⟩ := h'
  refine ⟨κ × κ', fun p => W p.1 ∩ W' p.2, fun p => r p.1, fun p => s' p.2, hW.inter hW',
    fun p x hx => hr _ hx.1, fun p x hx => hs' _ hx.2, ?_⟩
  have h1 := h.comp continuous_id (V := fun p : κ × κ' => W p.1 ∩ W' p.2) (r := Prod.fst)
    fun p x hx => hx.1
  have h2 := h'.comp continuous_id (V := fun p : κ × κ' => W p.1 ∩ W' p.2) (r := Prod.snd)
    fun p x hx => hx.2
  have h3 := b.isCocycle.refine_sub (W := fun p : κ × κ' => W p.1 ∩ W' p.2)
    (r := fun p => r' p.2) (s := fun p => s p.1) (fun p x hx => hr' _ hx.2)
    fun p x hx => hs _ hx.1
  refine ((h1.add h3).add h2).congr fun i j l x _ _ _ => ?_
  simp only [id]; abel

/-- The equivalence relation "same class". -/
instance setoid (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] : Setoid (Cocycle2 X A) where
  r := Rel
  iseqv := ⟨fun a => Rel.of_eq id id a.cover (fun _ => subset_rfl) (fun _ => subset_rfl)
    fun _ _ _ _ _ _ _ => rfl, Rel.symm, Rel.trans⟩

/-- The zero cocycle on the cover by the whole space. -/
def zero (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] : Cocycle2 X A :=
  ⟨PUnit, fun _ => univ, ⟨fun _ => isOpen_univ, fun _ => ⟨⟨⟩, trivial⟩⟩, fun _ _ _ _ => 0,
    (isCob2_zero _).isCocycle2⟩

/-- The sum of two cocycles, on the intersections of the sets of the two covers. -/
def add (a b : Cocycle2 X A) : Cocycle2 X A where
  ι := a.ι × b.ι
  U p := a.U p.1 ∩ b.U p.2
  cover := a.cover.inter b.cover
  k p q s x := a.k p.1 q.1 s.1 x + b.k p.2 q.2 s.2 x
  isCocycle :=
    { cont := fun p q s => ((a.isCocycle.cont p.1 q.1 s.1).mono
          fun x hx => ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2.1⟩).add
        ((b.isCocycle.cont p.2 q.2 s.2).mono fun x hx => ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2.2⟩)
      add := fun i j l p x hi hj hl hp => by
        have h1 := a.isCocycle.add _ _ _ _ x hi.1 hj.1 hl.1 hp.1
        have h2 := b.isCocycle.add _ _ _ _ x hi.2 hj.2 hl.2 hp.2
        have h3 := congrArg₂ (· + ·) h1 h2
        simp only [add_zero] at h3
        rw [← h3]; abel }

/-- The negative of a cocycle. -/
def neg (a : Cocycle2 X A) : Cocycle2 X A where
  ι := a.ι
  U := a.U
  cover := a.cover
  k i j l x := -a.k i j l x
  isCocycle :=
    { cont := fun i j l => (a.isCocycle.cont i j l).neg
      add := fun i j l p x hi hj hl hp => by
        have h1 := congrArg Neg.neg (a.isCocycle.add _ _ _ _ x hi hj hl hp)
        rw [neg_zero] at h1
        rw [← h1]; abel }

lemma add_congr {a a' b b' : Cocycle2 X A} (h : Rel a a') (h' : Rel b b') :
    Rel (add a b) (add a' b') := by
  obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
  obtain ⟨κ', W', r', s', hW', hr', hs', h'⟩ := h'
  refine ⟨κ × κ', fun p => W p.1 ∩ W' p.2, fun p => (r p.1, r' p.2), fun p => (s p.1, s' p.2),
    hW.inter hW', fun p x hx => ⟨hr _ hx.1, hr' _ hx.2⟩, fun p x hx => ⟨hs _ hx.1, hs' _ hx.2⟩, ?_⟩
  have h1 := h.comp continuous_id (V := fun p : κ × κ' => W p.1 ∩ W' p.2) (r := Prod.fst)
    fun p x hx => hx.1
  have h2 := h'.comp continuous_id (V := fun p : κ × κ' => W p.1 ∩ W' p.2) (r := Prod.snd)
    fun p x hx => hx.2
  refine (h1.add h2).congr fun i j l x _ _ _ => ?_
  simp only [id, add]; abel

lemma neg_congr {a b : Cocycle2 X A} (h : Rel a b) : Rel (neg a) (neg b) := by
  obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
  refine ⟨κ, W, r, s, hW, hr, hs, h.neg.congr fun i j l x _ _ _ => ?_⟩
  simp only [neg]; abel

/-- Pull-back along a continuous map. -/
def map (f : C(X, Y)) (a : Cocycle2 Y A) : Cocycle2 X A where
  ι := a.ι
  U i := f ⁻¹' a.U i
  cover := a.cover.preimage f.continuous
  k i j l x := a.k i j l (f x)
  isCocycle := a.isCocycle.comp f.continuous (r := id) fun _ => subset_rfl

omit [IsTopologicalAddGroup A] in
lemma map_congr (f : C(X, Y)) {a b : Cocycle2 Y A} (h : Rel a b) : Rel (map f a) (map f b) := by
  obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
  exact ⟨κ, fun k => f ⁻¹' W k, r, s, hW.preimage f.continuous, fun k => preimage_mono (hr k),
    fun k => preimage_mono (hs k), h.comp f.continuous (r := id) fun _ => subset_rfl⟩

lemma rel_zero_iff {a : Cocycle2 X A} : Rel a (zero X A) ↔
    ∃ (κ : Type u) (W : κ → Set X) (r : κ → a.ι), IsCover W ∧ (∀ k, W k ⊆ a.U (r k)) ∧
      IsCob2 W fun i j l => a.k (r i) (r j) (r l) := by
  constructor
  · rintro ⟨κ, W, r, s, hW, hr, -, h⟩
    exact ⟨κ, W, r, hW, hr, h.congr fun i j l x _ _ _ => sub_zero _⟩
  · rintro ⟨κ, W, r, hW, hr, h⟩
    exact ⟨κ, W, r, fun _ => ⟨⟩, hW, hr, fun _ => subset_univ _,
      h.congr fun i j l x _ _ _ => (sub_zero _).symm⟩

end Cocycle2

/-- The Čech cohomology group `H²(X; A)` with locally constant coefficients. -/
def H2 (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] : Type (max (u + 1) v) := Quotient (Cocycle2.setoid X A)

namespace H2

variable [IsTopologicalAddGroup A]

/-- The class of a cocycle. -/
def mk (a : Cocycle2 X A) : H2 X A := Quotient.mk _ a

lemma mk_eq_iff {a b : Cocycle2 X A} : mk a = mk b ↔ a.Rel b := Quotient.eq

lemma ind {p : H2 X A → Prop} (h : ∀ a, p (mk a)) (x : H2 X A) : p x := Quotient.ind h x

instance : Zero (H2 X A) := ⟨mk (Cocycle2.zero X A)⟩
instance : Add (H2 X A) :=
  ⟨Quotient.map₂ Cocycle2.add fun _ _ h _ _ h' => Cocycle2.add_congr h h'⟩
instance : Neg (H2 X A) := ⟨Quotient.map Cocycle2.neg fun _ _ h => Cocycle2.neg_congr h⟩

instance : AddCommGroup (H2 X A) where
  add_assoc x y z := by
    induction x using ind with | _ a; induction y using ind with | _ b
    induction z using ind with | _ c
    exact Quotient.sound (Cocycle2.Rel.of_eq id (fun p => (p.1.1, p.1.2, p.2))
      ((a.add b).add c).cover (fun _ => subset_rfl)
      (fun _ _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩) fun _ _ _ _ _ _ _ => add_assoc _ _ _)
  zero_add x := by
    induction x using ind with | _ a
    exact Quotient.sound (Cocycle2.Rel.of_eq (fun i => (⟨⟩, i)) id a.cover
      (fun _ _ hx => ⟨trivial, hx⟩) (fun _ => subset_rfl) fun _ _ _ _ _ _ _ => zero_add _)
  add_zero x := by
    induction x using ind with | _ a
    exact Quotient.sound (Cocycle2.Rel.of_eq (fun i => (i, ⟨⟩)) id a.cover
      (fun _ _ hx => ⟨hx, trivial⟩) (fun _ => subset_rfl) fun _ _ _ _ _ _ _ => add_zero _)
  add_comm x y := by
    induction x using ind with | _ a; induction y using ind with | _ b
    exact Quotient.sound (Cocycle2.Rel.of_eq id Prod.swap (a.add b).cover (fun _ => subset_rfl)
      (fun _ _ hx => ⟨hx.2, hx.1⟩) fun _ _ _ _ _ _ _ => add_comm _ _)
  neg_add_cancel x := by
    induction x using ind with | _ a
    exact Quotient.sound (Cocycle2.Rel.of_eq (fun i => (i, i)) (fun _ => ⟨⟩) a.cover
      (fun _ _ hx => ⟨hx, hx⟩) (fun _ => subset_univ _) fun _ _ _ _ _ _ _ => neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- A class is zero iff the cocycle is a coboundary on some refinement of its cover. -/
lemma mk_eq_zero_iff {a : Cocycle2 X A} : mk a = 0 ↔
    ∃ (κ : Type u) (W : κ → Set X) (r : κ → a.ι), IsCover W ∧ (∀ k, W k ⊆ a.U (r k)) ∧
      IsCob2 W fun i j l => a.k (r i) (r j) (r l) := mk_eq_iff.trans Cocycle2.rel_zero_iff

/-- The pull-back `f^* : H²(Y; A) → H²(X; A)`. -/
def map (f : C(X, Y)) : H2 Y A →+ H2 X A where
  toFun := Quotient.map (Cocycle2.map f) fun _ _ h => Cocycle2.map_congr f h
  map_zero' := Quotient.sound (Cocycle2.Rel.of_eq id id
    ((Cocycle2.zero Y A).map f).cover (fun _ => subset_rfl) (fun _ => subset_rfl)
    fun _ _ _ _ _ _ _ => rfl)
  map_add' x y := by
    induction x using ind with | _ a; induction y using ind with | _ b
    rfl

end H2

/-! ### The cup square and the connecting map -/

/-- Reduction of the coefficients modulo two, on cocycles. -/
def Cocycle1.red (a : Cocycle1 X (ZMod 4)) : Cocycle1 X (ZMod 2) where
  ι := a.ι
  U := a.U
  cover := a.cover
  c i j x := HouseholderSeam.red (a.c i j x)
  isCocycle :=
    { cont := fun i j => cont1 _ (a.isCocycle.cont i j)
      add := fun i j l x hi hj hl => by rw [← map_add, a.isCocycle.add i j l x hi hj hl] }

/-- The reduction `H¹(X; ℤ/4) → H¹(X; ℤ/2)`. -/
def H1.red : H1 X (ZMod 4) →+ H1 X (ZMod 2) where
  toFun := Quotient.map Cocycle1.red fun a b h => by
    obtain ⟨κ, W, r, s, hW, hr, hs, b, hb, h⟩ := h
    refine ⟨κ, W, r, s, hW, hr, hs, fun i x => HouseholderSeam.red (b i x),
      fun i => cont1 _ (hb i), fun i j x hi hj => ?_⟩
    have e := congrArg HouseholderSeam.red (h i j x hi hj)
    rw [map_sub, map_sub] at e
    exact e
  map_zero' := Quotient.sound (Cocycle1.Rel.of_eq id id
    (Cocycle1.zero X (ZMod 4)).cover (fun _ => subset_rfl) (fun _ => subset_rfl)
    fun _ _ _ _ _ => map_zero _)
  map_add' x y := by
    induction x using H1.ind with | _ a; induction y using H1.ind with | _ b
    exact Quotient.sound (Cocycle1.Rel.of_eq id id (a.add b).cover (fun _ => subset_rfl)
      (fun _ => subset_rfl) fun _ _ _ _ _ => map_add _ _ _)

/-- The Alexander-Whitney square of a cocycle. -/
def Cocycle1.sq (a : Cocycle1 X (ZMod 2)) : Cocycle2 X (ZMod 2) :=
  ⟨a.ι, a.U, a.cover, cupSq a.c, isCocycle2_cupSq a.isCocycle⟩

/-- Cohomologous cocycles have cohomologous squares. -/
lemma cupSq_congr {I : Type*} {U : I → Set X} {a a' : I → I → X → ZMod 2}
    (ha' : IsCocycle1 U a') (h : IsCob1 U fun i j x => a i j x - a' i j x) :
    IsCob2 U fun i j l x => cupSq a i j l x - cupSq a' i j l x := by
  obtain ⟨b, hb, h⟩ := h
  have hb1 : ∀ i j, ContinuousOn (b i) (U i ∩ U j) := fun i j => (hb i).mono inter_subset_left
  have hb2 : ∀ i j, ContinuousOn (b j) (U i ∩ U j) := fun i j => (hb j).mono inter_subset_right
  refine ⟨fun i j x => -(a' i j x * b j x) + b i x * a' i j x + b i x * (b j x - b i x),
    fun i j => ?_, fun i j l x hi hj hl => ?_⟩
  · have hc := ha'.cont i j
    exact ((hc.mul (hb2 i j)).neg.add ((hb1 i j).mul hc)).add
      ((hb1 i j).mul ((hb2 i j).sub (hb1 i j)))
  · have e1 : b j x - b i x = a i j x - a' i j x := h i j x hi hj
    have e2 : b l x - b j x = a j l x - a' j l x := h j l x hj hl
    have e3 := ha'.add i j l x hi hj hl
    rw [eq_sub_iff_add_eq] at e1 e2
    simp only [dl, cupSq, ← e1, ← e2, ← e3]; ring

/-- The cup square `x ↦ x ⌣ x`, `H¹(X; ℤ/2) → H²(X; ℤ/2)`. -/
def H1.sq : H1 X (ZMod 2) → H2 X (ZMod 2) :=
  Quotient.map Cocycle1.sq fun a b h => by
    obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
    exact ⟨κ, W, r, s, hW, hr, hs, cupSq_congr
      (b.isCocycle.comp continuous_id hs) h⟩

lemma H1.sq_mk (a : Cocycle1 X (ZMod 2)) : (H1.mk a).sq = H2.mk a.sq := rfl

lemma H1.sq_zero : (0 : H1 X (ZMod 2)).sq = 0 :=
  Quotient.sound (Cocycle2.Rel.of_eq id id (Cocycle1.zero X (ZMod 2)).cover (fun _ => subset_rfl)
    (fun _ => subset_rfl) fun _ _ _ _ _ _ _ => zero_mul _)

/-- Naturality of the cup square. -/
lemma H1.sq_map (f : C(X, Y)) (x : H1 Y (ZMod 2)) : (H1.map f x).sq = H2.map f x.sq := by
  induction x using H1.ind with | _ a; rfl

/-- "Lift, apply `δ`": the cocycle obtained from the lift by `0, 1`. -/
def Cocycle1.bock (a : Cocycle1 X (ZMod 2)) : Cocycle2 X (ZMod 2) where
  ι := a.ι
  U := a.U
  cover := a.cover
  k i j l x := half (dl (fun i j x => lift4 (a.c i j x)) i j l x)
  isCocycle := (IsBockstein.cohomologous a.isCocycle ⟨fun i j x => lift4 (a.c i j x),
    fun i j => cont1 lift4 (a.isCocycle.cont i j), fun _ _ _ _ _ => red_lift4 _,
    exists_isBockstein a.isCocycle fun _ _ _ _ _ => red_lift4 _⟩).1

lemma Cocycle1.bock_rel_sq (a : Cocycle1 X (ZMod 2)) : a.bock.Rel a.sq := by
  refine Cocycle2.Rel.of_eq id id a.cover (fun _ => subset_rfl) (fun _ => subset_rfl)
    fun i j l x hi hj hl => dbl_injective ?_
  have h : lift4 (a.c i j x) + lift4 (a.c j l x) - lift4 (a.c i l x) =
      dbl (a.c i j x * a.c j l x) := by
    rw [← lift4_add, a.isCocycle.add i j l x hi hj hl]
  change dbl (half _) = dbl (a.c i j x * a.c j l x)
  rw [← h]
  refine (exists_isBockstein (e := fun i j x => lift4 (a.c i j x)) a.isCocycle
    (fun _ _ _ _ _ => red_lift4 _) i j l x hi hj hl).symm.trans ?_
  simp only [dl]; ring

/-- The connecting map `β : H¹(X; ℤ/2) → H²(X; ℤ/2)` of `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`. -/
def H1.bock : H1 X (ZMod 2) → H2 X (ZMod 2) :=
  Quotient.map Cocycle1.bock fun a b h =>
    (a.bock_rel_sq.trans (H2.mk_eq_iff.1 (congrArg H1.sq (H1.mk_eq_iff.2 h)))).trans
      b.bock_rel_sq.symm

/-- **Proposition 3.1(1)**: `β(x) = x ⌣ x`. -/
theorem H1.bock_eq_sq (x : H1 X (ZMod 2)) : x.bock = x.sq := by
  induction x using H1.ind with | _ a; exact H2.mk_eq_iff.2 a.bock_rel_sq

/-- The connecting map can be computed with any locally constant lift `e` of the cocycle to `ℤ/4`:
if `k` is the coboundary of `e`, then `β[a] = [k]`. -/
theorem H1.bock_mk (a : Cocycle1 X (ZMod 2)) {k : a.ι → a.ι → a.ι → X → ZMod 2}
    (hk : IsBockstein a.U a.c k) :
    (H1.mk a).bock = H2.mk ⟨a.ι, a.U, a.cover, k, (hk.cohomologous a.isCocycle).1⟩ := by
  rw [H1.bock_eq_sq, H1.sq_mk, eq_comm, H2.mk_eq_iff]
  exact ⟨a.ι, a.U, id, id, a.cover, fun _ => subset_rfl, fun _ => subset_rfl,
    (hk.cohomologous a.isCocycle).2⟩

/-- **Theorem 9.1(2)** for spaces: the class `χ ⌣ χ` is zero iff `χ` lifts to `H¹(X; ℤ/4)`. -/
theorem H1.sq_eq_zero_iff (x : H1 X (ZMod 2)) : x.sq = 0 ↔ ∃ y : H1 X (ZMod 4), y.red = x := by
  constructor
  · induction x using H1.ind with | _ a
    intro h
    obtain ⟨κ, W, r, hW, hr, h⟩ := H2.mk_eq_zero_iff.1 h
    obtain ⟨c, hc, hc'⟩ := (cupSq_cob_iff
      (a.isCocycle.comp continuous_id (V := W) (r := r) hr)).1 h
    refine ⟨H1.mk ⟨κ, W, hW, c, hc⟩, H1.mk_eq_iff.2 ?_⟩
    exact Cocycle1.Rel.of_eq id r hW (fun _ => subset_rfl) hr hc'
  · rintro ⟨y, rfl⟩
    induction y using H1.ind with | _ c
    refine H2.mk_eq_zero_iff.2 ⟨c.ι, c.U, id, c.cover, fun _ => subset_rfl, ?_⟩
    exact (cupSq_cob_iff c.red.isCocycle).2 ⟨c.c, c.isCocycle, fun i j x _ _ => rfl⟩

end HouseholderSeam
