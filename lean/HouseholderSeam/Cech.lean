/-
"The Householder Seam is the Self-Cup of the Tautological Class", Sections 2, 3 and 9: Čech cochains
with locally constant coefficients on an open cover.

A cochain is a family of functions on the overlaps, and "locally constant" is continuity into a
discrete group. No good cover is needed. The file defines cocycles and coboundaries in degrees one
and two, the Alexander-Whitney square `a ⌣ a` and the connecting map of `ℤ/2 → ℤ/4 → ℤ/2`, and
proves:

* `cupSq_cob_iff`: `a ⌣ a` is a coboundary iff `a` lifts to a cocycle with values in `ℤ/4` (Theorem
  9.1(2) for spaces, on a fixed cover);
* `IsBockstein.cohomologous`: "lift, apply `δ`" gives `a ⌣ a` up to a coboundary, for every lift
  (Proposition 3.1(1));
* `IsCocycle1.isCob1_of_simplyConnected`: on a simply connected, locally path connected space every
  cocycle of degree one is a coboundary on its own cover. The cocycle glues a covering space, and
  the identity lifts to it.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMod

namespace HouseholderSeam

open Set Topology

variable {X Y I J A : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open cover. -/
structure IsCover (U : I → Set X) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  exists_mem : ∀ x, ∃ i, x ∈ U i

lemma IsCover.preimage {U : I → Set Y} (hU : IsCover U) {f : X → Y} (hf : Continuous f) :
    IsCover fun i => f ⁻¹' U i where
  isOpen i := (hU.isOpen i).preimage hf
  exists_mem x := hU.exists_mem (f x)

lemma IsCover.inter {U : I → Set X} {V : J → Set X} (hU : IsCover U) (hV : IsCover V) :
    IsCover fun p : I × J => U p.1 ∩ V p.2 where
  isOpen p := (hU.isOpen _).inter (hV.isOpen _)
  exists_mem x := by
    obtain ⟨i, hi⟩ := hU.exists_mem x
    obtain ⟨j, hj⟩ := hV.exists_mem x
    exact ⟨(i, j), hi, hj⟩

/-! ### Cochains -/

section Cochains

variable [AddCommGroup A] [TopologicalSpace A]

/-- A Čech cocycle of degree one on `U`. For a discrete group `A`, continuity means that the
functions are locally constant. -/
structure IsCocycle1 (U : I → Set X) (c : I → I → X → A) : Prop where
  cont : ∀ i j, ContinuousOn (c i j) (U i ∩ U j)
  add : ∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → c i j x + c j l x = c i l x

/-- `c` is the coboundary of a cochain of degree zero on `U`. -/
def IsCob1 (U : I → Set X) (c : I → I → X → A) : Prop :=
  ∃ b : I → X → A, (∀ i, ContinuousOn (b i) (U i)) ∧
    ∀ i j x, x ∈ U i → x ∈ U j → b j x - b i x = c i j x

/-- The coboundary of a cochain of degree one. -/
def dl (e : I → I → X → A) (i j l : I) (x : X) : A := e j l x - e i l x + e i j x

/-- A Čech cocycle of degree two on `U`. -/
structure IsCocycle2 (U : I → Set X) (k : I → I → I → X → A) : Prop where
  cont : ∀ i j l, ContinuousOn (k i j l) (U i ∩ U j ∩ U l)
  add : ∀ i j l p x, x ∈ U i → x ∈ U j → x ∈ U l → x ∈ U p →
    k j l p x - k i l p x + k i j p x - k i j l x = 0

/-- `k` is the coboundary of a cochain of degree one on `U`. -/
def IsCob2 (U : I → Set X) (k : I → I → I → X → A) : Prop :=
  ∃ e : I → I → X → A, (∀ i j, ContinuousOn (e i j) (U i ∩ U j)) ∧
    ∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → dl e i j l x = k i j l x

lemma IsCocycle1.self {U : I → Set X} {c : I → I → X → A} (hc : IsCocycle1 U c) {i : I} {x : X}
    (hi : x ∈ U i) : c i i x = 0 := by
  simpa using hc.add i i i x hi hi hi

lemma IsCocycle1.symm {U : I → Set X} {c : I → I → X → A} (hc : IsCocycle1 U c) {i j : I} {x : X}
    (hi : x ∈ U i) (hj : x ∈ U j) : c j i x = -c i j x := by
  have := hc.add i j i x hi hj hi
  rw [hc.self hi] at this
  exact (neg_eq_of_add_eq_zero_right this).symm

/-- Restriction to a finer cover, and pull-back along a continuous map. -/
lemma IsCocycle1.comp {U : I → Set Y} {c : I → I → Y → A} (hc : IsCocycle1 U c) {f : X → Y}
    (hf : Continuous f) {V : J → Set X} {r : J → I} (hV : ∀ j, V j ⊆ f ⁻¹' U (r j)) :
    IsCocycle1 V fun i j x => c (r i) (r j) (f x) where
  cont _ _ := (hc.cont _ _).comp hf.continuousOn fun _ hx => ⟨hV _ hx.1, hV _ hx.2⟩
  add _ _ _ _ hi hj hl := hc.add _ _ _ _ (hV _ hi) (hV _ hj) (hV _ hl)

lemma IsCob1.comp {U : I → Set Y} {c : I → I → Y → A} (hc : IsCob1 U c) {f : X → Y}
    (hf : Continuous f) {V : J → Set X} {r : J → I} (hV : ∀ j, V j ⊆ f ⁻¹' U (r j)) :
    IsCob1 V fun i j x => c (r i) (r j) (f x) := by
  obtain ⟨b, hb, h⟩ := hc
  exact ⟨fun j x => b (r j) (f x), fun j => (hb _).comp hf.continuousOn fun _ hx => hV _ hx,
    fun i j x hi hj => h _ _ _ (hV _ hi) (hV _ hj)⟩

lemma IsCocycle2.comp {U : I → Set Y} {k : I → I → I → Y → A} (hk : IsCocycle2 U k) {f : X → Y}
    (hf : Continuous f) {V : J → Set X} {r : J → I} (hV : ∀ j, V j ⊆ f ⁻¹' U (r j)) :
    IsCocycle2 V fun i j l x => k (r i) (r j) (r l) (f x) where
  cont _ _ _ := (hk.cont _ _ _).comp hf.continuousOn
    fun _ hx => ⟨⟨hV _ hx.1.1, hV _ hx.1.2⟩, hV _ hx.2⟩
  add _ _ _ _ _ hi hj hl hp := hk.add _ _ _ _ _ (hV _ hi) (hV _ hj) (hV _ hl) (hV _ hp)

lemma IsCob2.comp {U : I → Set Y} {k : I → I → I → Y → A} (hk : IsCob2 U k) {f : X → Y}
    (hf : Continuous f) {V : J → Set X} {r : J → I} (hV : ∀ j, V j ⊆ f ⁻¹' U (r j)) :
    IsCob2 V fun i j l x => k (r i) (r j) (r l) (f x) := by
  obtain ⟨e, he, h⟩ := hk
  exact ⟨fun i j x => e (r i) (r j) (f x), fun i j => (he _ _).comp hf.continuousOn
    fun _ hx => ⟨hV _ hx.1, hV _ hx.2⟩, fun i j l x hi hj hl =>
      h _ _ _ _ (hV _ hi) (hV _ hj) (hV _ hl)⟩

section Group

variable [IsTopologicalAddGroup A]

lemma IsCob1.isCocycle1 {U : I → Set X} {c : I → I → X → A} (hc : IsCob1 U c) :
    IsCocycle1 U c := by
  obtain ⟨b, hb, h⟩ := hc
  refine ⟨fun i j => ?_, fun i j l x hi hj hl => ?_⟩
  · refine (((hb j).mono inter_subset_right).sub ((hb i).mono inter_subset_left)).congr ?_
    exact fun x hx => (h i j x hx.1 hx.2).symm
  · rw [← h i j x hi hj, ← h j l x hj hl, ← h i l x hi hl]; abel

lemma continuousOn_dl {U : I → Set X} {e : I → I → X → A}
    (he : ∀ i j, ContinuousOn (e i j) (U i ∩ U j)) (i j l : I) :
    ContinuousOn (dl e i j l) (U i ∩ U j ∩ U l) :=
  (((he j l).mono fun _ hx => ⟨hx.1.2, hx.2⟩).sub ((he i l).mono fun _ hx => ⟨hx.1.1, hx.2⟩)).add
    ((he i j).mono fun _ hx => hx.1)

/-- `δδ = 0`. -/
lemma IsCob2.isCocycle2 {U : I → Set X} {k : I → I → I → X → A} (hk : IsCob2 U k) :
    IsCocycle2 U k := by
  obtain ⟨e, he, h⟩ := hk
  refine ⟨fun i j l => ?_, fun i j l p x hi hj hl hp => ?_⟩
  · exact (continuousOn_dl he i j l).congr fun x hx => (h i j l x hx.1.1 hx.1.2 hx.2).symm
  · rw [← h j l p x hj hl hp, ← h i l p x hi hl hp, ← h i j p x hi hj hp, ← h i j l x hi hj hl]
    simp only [dl]; abel

lemma IsCob1.add {U : I → Set X} {c d : I → I → X → A} (hc : IsCob1 U c) (hd : IsCob1 U d) :
    IsCob1 U fun i j x => c i j x + d i j x := by
  obtain ⟨b, hb, h⟩ := hc
  obtain ⟨b', hb', h'⟩ := hd
  refine ⟨fun i x => b i x + b' i x, fun i => (hb i).add (hb' i), fun i j x hi hj => ?_⟩
  change (b j x + b' j x) - (b i x + b' i x) = c i j x + d i j x
  rw [← h i j x hi hj, ← h' i j x hi hj]; abel

lemma IsCob1.neg {U : I → Set X} {c : I → I → X → A} (hc : IsCob1 U c) :
    IsCob1 U fun i j x => -c i j x := by
  obtain ⟨b, hb, h⟩ := hc
  refine ⟨fun i x => -b i x, fun i => (hb i).neg, fun i j x hi hj => ?_⟩
  change -b j x - -b i x = -c i j x
  rw [← h i j x hi hj]; abel

lemma IsCob2.add {U : I → Set X} {c d : I → I → I → X → A} (hc : IsCob2 U c) (hd : IsCob2 U d) :
    IsCob2 U fun i j l x => c i j l x + d i j l x := by
  obtain ⟨b, hb, h⟩ := hc
  obtain ⟨b', hb', h'⟩ := hd
  refine ⟨fun i j x => b i j x + b' i j x, fun i j => (hb i j).add (hb' i j),
    fun i j l x hi hj hl => ?_⟩
  change _ = c i j l x + d i j l x
  rw [← h i j l x hi hj hl, ← h' i j l x hi hj hl]; simp only [dl]; abel

lemma IsCob2.neg {U : I → Set X} {c : I → I → I → X → A} (hc : IsCob2 U c) :
    IsCob2 U fun i j l x => -c i j l x := by
  obtain ⟨b, hb, h⟩ := hc
  refine ⟨fun i j x => -b i j x, fun i j => (hb i j).neg, fun i j l x hi hj hl => ?_⟩
  change _ = -c i j l x
  rw [← h i j l x hi hj hl]; simp only [dl]; abel

end Group

lemma IsCob1.congr {U : I → Set X} {c d : I → I → X → A} (hc : IsCob1 U c)
    (h : ∀ i j x, x ∈ U i → x ∈ U j → c i j x = d i j x) : IsCob1 U d := by
  obtain ⟨b, hb, e⟩ := hc
  exact ⟨b, hb, fun i j x hi hj => (e i j x hi hj).trans (h i j x hi hj)⟩

lemma IsCob2.congr {U : I → Set X} {c d : I → I → I → X → A} (hc : IsCob2 U c)
    (h : ∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → c i j l x = d i j l x) : IsCob2 U d := by
  obtain ⟨b, hb, e⟩ := hc
  exact ⟨b, hb, fun i j l x hi hj hl => (e i j l x hi hj hl).trans (h i j l x hi hj hl)⟩

lemma isCob1_zero (U : I → Set X) : IsCob1 U fun _ _ _ => (0 : A) :=
  ⟨fun _ _ => 0, fun _ => continuousOn_const, fun _ _ _ _ _ => sub_zero 0⟩

lemma isCob2_zero (U : I → Set X) : IsCob2 U fun _ _ _ _ => (0 : A) :=
  ⟨fun _ _ _ => 0, fun _ _ => continuousOn_const, fun _ _ _ _ _ _ _ => by simp [dl]⟩

end Cochains

/-! ### The coefficient extension `ℤ/2 → ℤ/4 → ℤ/2` -/

/-- Reduction `ℤ/4 → ℤ/2`. -/
def red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)

/-- The set-theoretic section `0 ↦ 0`, `1 ↦ 1` of `red`. -/
def lift4 (x : ZMod 2) : ZMod 4 := (x.val : ZMod 4)

/-- The inclusion `ℤ/2 → ℤ/4`, `x ↦ 2x`. -/
def dbl (x : ZMod 2) : ZMod 4 := 2 * lift4 x

/-- The upper digit: `0, 1, 2, 3 ↦ 0, 0, 1, 1`. On the image of `dbl` it is the inverse of `dbl`. -/
def half (x : ZMod 4) : ZMod 2 := ((x.val / 2 : ℕ) : ZMod 2)

lemma red_lift4 : ∀ x, red (lift4 x) = x := by decide
lemma red_dbl : ∀ x, red (dbl x) = 0 := by decide
lemma half_dbl : ∀ x, half (dbl x) = x := by decide
lemma dbl_injective : Function.Injective dbl := Function.LeftInverse.injective half_dbl
lemma dbl_add : ∀ x y, dbl (x + y) = dbl x + dbl y := by decide
lemma dbl_neg : ∀ x, dbl (-x) = -dbl x := by decide
lemma dbl_sub : ∀ x y, dbl (x - y) = dbl x - dbl y := by decide

/-- The kernel of `red` is the image of `dbl`. -/
lemma eq_dbl_half : ∀ x : ZMod 4, red x = 0 → x = dbl (half x) := by decide

/-- `x + y - (x ⊕ y) = 2xy`, the identity in the integral witness of Proposition 3.1. -/
lemma lift4_add : ∀ x y : ZMod 2, lift4 x + lift4 y - lift4 (x + y) = dbl (x * y) := by decide

/-- The extension does not split. -/
theorem no_section : ¬ ∃ s : ZMod 2 →+ ZMod 4, ∀ x, red (s x) = x := by
  rintro ⟨s, hs⟩
  have h1 : s 1 + s 1 = 0 := by rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  have h2 := hs 1
  revert h1 h2
  generalize s 1 = t
  revert t; decide

/-- The Alexander-Whitney square `(a ⌣ a)_{ijl} = a_{ij} a_{jl}`. -/
def cupSq (a : I → I → X → ZMod 2) (i j l : I) (x : X) : ZMod 2 := a i j x * a j l x

section Discrete

variable {B C : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B]
  [DiscreteTopology B] [TopologicalSpace C]

lemma cont1 (φ : A → C) {f : X → A} {s : Set X} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => φ (f x)) s :=
  (continuous_of_discreteTopology (f := φ)).comp_continuousOn hf

lemma cont2 (φ : A → B → C) {f : X → A} {g : X → B} {s : Set X} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => φ (f x) (g x)) s :=
  (continuous_of_discreteTopology (f := fun p : A × B => φ p.1 p.2)).comp_continuousOn
    (hf.prodMk hg)

end Discrete

variable {U : I → Set X}

/-- `a ⌣ a` is a cocycle. -/
lemma isCocycle2_cupSq {a : I → I → X → ZMod 2} (ha : IsCocycle1 U a) :
    IsCocycle2 U (cupSq a) where
  cont i j l := cont2 (· * ·) ((ha.cont i j).mono fun _ hx => hx.1)
    ((ha.cont j l).mono fun _ hx => ⟨hx.1.2, hx.2⟩)
  add i j l p x hi hj hl hp := by
    simp only [cupSq, ← ha.add i j l x hi hj hl, ← ha.add j l p x hj hl hp]; ring

/-- **Theorem 9.1(2)** for a space, on a fixed cover: `χ ⌣ χ` is a coboundary iff `χ` lifts to a
cocycle with values in `ℤ/4`. -/
theorem cupSq_cob_iff {a : I → I → X → ZMod 2} (ha : IsCocycle1 U a) :
    IsCob2 U (cupSq a) ↔ ∃ c : I → I → X → ZMod 4, IsCocycle1 U c ∧
      ∀ i j x, x ∈ U i → x ∈ U j → red (c i j x) = a i j x := by
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨fun i j x => lift4 (a i j x) - dbl (e i j x),
      ⟨fun i j => cont2 (fun p q => lift4 p - dbl q) (ha.cont i j) (he i j), ?_⟩, ?_⟩
    · intro i j l x hi hj hl
      have h1 := h i j l x hi hj hl
      have h2 := lift4_add (a i j x) (a j l x)
      rw [ha.add i j l x hi hj hl] at h2
      have h3 : dbl (e j l x) - dbl (e i l x) + dbl (e i j x) = dbl (a i j x * a j l x) := by
        rw [← dbl_sub, ← dbl_add]; exact congrArg dbl h1
      linear_combination h2 - h3
    · intro i j x _ _
      rw [map_sub, red_lift4, red_dbl, sub_zero]
  · rintro ⟨c, hc, h⟩
    refine ⟨fun i j x => half (c i j x), fun i j => cont1 half (hc.cont i j), ?_⟩
    intro i j l x hi hj hl
    simp only [dl, cupSq, ← h i j x hi hj, ← h j l x hj hl, ← hc.add i j l x hi hj hl]
    generalize c i j x = p
    generalize c j l x = q
    revert p q; decide

/-! ### The connecting map -/

/-- `k` is obtained from the `ℤ/2` cocycle `a` by "lift, apply `δ`": `e` is a locally constant lift
of `a` to `ℤ/4`, and its coboundary is `k`, embedded by `ℤ/2 → ℤ/4`. -/
def IsBockstein (U : I → Set X) (a : I → I → X → ZMod 2) (k : I → I → I → X → ZMod 2) : Prop :=
  ∃ e : I → I → X → ZMod 4, (∀ i j, ContinuousOn (e i j) (U i ∩ U j)) ∧
    (∀ i j x, x ∈ U i → x ∈ U j → red (e i j x) = a i j x) ∧
    ∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → dl e i j l x = dbl (k i j l x)

/-- The lift by `0, 1` gives `a ⌣ a` on the nose. This is the integral witness in the proof of
Proposition 3.1. -/
theorem isBockstein_cupSq {a : I → I → X → ZMod 2} (ha : IsCocycle1 U a) :
    IsBockstein U a (cupSq a) := by
  refine ⟨fun i j x => lift4 (a i j x), fun i j => cont1 lift4 (ha.cont i j),
    fun i j x _ _ => red_lift4 _, fun i j l x hi hj hl => ?_⟩
  rw [cupSq, ← lift4_add, ha.add i j l x hi hj hl, dl]; ring

/-- A lift exists, and every lift gives a `k`. -/
theorem exists_isBockstein {a : I → I → X → ZMod 2} (ha : IsCocycle1 U a)
    {e : I → I → X → ZMod 4} (he : ∀ i j x, x ∈ U i → x ∈ U j → red (e i j x) = a i j x)
    (i j l : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hl : x ∈ U l) :
    dl e i j l x = dbl (half (dl e i j l x)) := by
  refine eq_dbl_half _ ?_
  rw [dl, map_add, map_sub, he j l x hj hl, he i l x hi hl, he i j x hi hj,
    ← ha.add i j l x hi hj hl]
  ring

/-- **Proposition 3.1(1)**, `β(a) = a ⌣ a`, on a fixed cover: whatever lift is used, the result is a
cocycle and differs from `a ⌣ a` by a coboundary. -/
theorem IsBockstein.cohomologous {a : I → I → X → ZMod 2} {k : I → I → I → X → ZMod 2}
    (ha : IsCocycle1 U a) (hk : IsBockstein U a k) :
    IsCocycle2 U k ∧ IsCob2 U fun i j l x => k i j l x - cupSq a i j l x := by
  have key : IsCob2 U fun i j l x => k i j l x - cupSq a i j l x := by
    obtain ⟨e, he, h1, h2⟩ := hk
    refine ⟨fun i j x => half (e i j x - lift4 (a i j x)),
      fun i j => cont2 (fun p q => half (p - lift4 q)) (he i j) (ha.cont i j), ?_⟩
    intro i j l x hi hj hl
    apply dbl_injective
    have h3 : ∀ i j, x ∈ U i → x ∈ U j →
        dbl (half (e i j x - lift4 (a i j x))) = e i j x - lift4 (a i j x) := fun i j hi hj => by
      refine (eq_dbl_half _ ?_).symm
      rw [map_sub, red_lift4, h1 i j x hi hj, sub_self]
    have h4 := lift4_add (a i j x) (a j l x)
    rw [ha.add i j l x hi hj hl] at h4
    have h5 := h2 i j l x hi hj hl
    simp only [dl] at h5 ⊢
    rw [dbl_add, dbl_sub, dbl_sub, h3 i j hi hj, h3 j l hj hl, h3 i l hi hl, cupSq, ← h5, ← h4]
    ring
  refine ⟨?_, key⟩
  have h1 := key.isCocycle2
  have h2 := isCocycle2_cupSq ha
  constructor
  · intro i j l
    refine ((h1.cont i j l).add (h2.cont i j l)).congr fun x _ => by simp
  · intro i j l p x hi hj hl hp
    linear_combination h1.add i j l p x hi hj hl hp + h2.add i j l p x hi hj hl hp

/-! ### Simply connected spaces -/

section SimplyConnected

variable [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]

/-- The covering space glued from the sets `U i × A` by the cocycle `c`. -/
noncomputable def glue {c : I → I → X → A} (hU : IsCover U) (hc : IsCocycle1 U c) :
    FiberBundleCore I X A where
  baseSet := U
  isOpen_baseSet := hU.isOpen
  indexAt x := (hU.exists_mem x).choose
  mem_baseSet_at x := (hU.exists_mem x).choose_spec
  coordChange i j x v := v + c i j x
  coordChange_self i x hx v := by rw [hc.self hx, add_zero]
  continuousOn_coordChange i j :=
    cont2 (fun v w : A => v + w) continuousOn_snd
      ((hc.cont i j).comp continuousOn_fst fun p hp => hp.1)
  coordChange_comp i j l x hx v := by rw [add_assoc, hc.add i j l x hx.1.1 hx.1.2 hx.2]

/-- On a simply connected, locally path connected space every locally constant cocycle of degree one
is a coboundary, on the same cover. -/
theorem IsCocycle1.isCob1_of_simplyConnected [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {c : I → I → X → A} (hU : IsCover U) (hc : IsCocycle1 U c) : IsCob1 U c := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have cov : IsCoveringMap (glue hU hc).proj := FiberBundle.isCoveringMap
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀
    (⟨x₀, (0 : A)⟩ : (glue hU hc).TotalSpace) rfl
  have hF' : ∀ x, (F x).proj = x := fun x => congrFun hF x
  refine ⟨fun i x => ((glue hU hc).localTriv i (F x)).2, fun i => ?_, fun i j x hi hj => ?_⟩
  · refine continuous_snd.comp_continuousOn (ContinuousOn.comp
      ((glue hU hc).localTriv i).continuousOn F.continuous.continuousOn fun x hx => ?_)
    rw [((glue hU hc).localTriv i).mem_source]
    change (F x).proj ∈ U i
    rwa [hF']
  · have hm := (glue hU hc).mem_baseSet_at x
    simp only [FiberBundleCore.localTriv_apply, hF']
    change (_ + c _ j x) - (_ + c _ i x) = c i j x
    rw [← hc.add _ i j x hm hi hj]; abel

end SimplyConnected

end HouseholderSeam
