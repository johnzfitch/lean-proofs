/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(1) and Theorem
8.1(2): the cup product of two classes of degree one, and the operation `Sq¹` in this degree.

The file defines `H1.cup : H¹(X; ℤ/2) × H¹(X; ℤ/2) → H²(X; ℤ/2)` by the Alexander-Whitney formula
`(a ⌣ b)_{ijl} = a_{ij} b_{jl}` and proves that it is well defined, bilinear, natural and
commutative, and that `x ⌣ x` is the square `H1.sq` of `CechGroups.lean`. It proves that the
connecting map `β` of `ℤ/2 → ℤ/4 → ℤ/2` is additive (`H1.bock_add`), and names it `H1.Sq1`.

Mathlib has no Steenrod operations. `H1.Sq1` is the operation that the Steenrod axioms prescribe in
degree one. The unstable axiom `Sq¹(x) = x ⌣ x` for `x` of degree one determines it, and
`H1.Sq1_spec` proves this equation together with the other properties that the paper uses:
additivity, naturality, the equality with the Bockstein, and the criterion for `Sq¹(x) = 0`. The
operation `Sq¹` in other degrees, and `Sqⁱ` for `i > 1`, are not defined.
-/
import HouseholderSeam.EdgeLift

namespace HouseholderSeam

open Set Topology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The cup product in degrees one and one -/

section Cochains

variable {I : Type*} {U : I → Set X}

/-- The Alexander-Whitney product `(a ⌣ b)_{ijl} = a_{ij} b_{jl}`. -/
def cup (a b : I → I → X → ZMod 2) (i j l : I) (x : X) : ZMod 2 := a i j x * b j l x

/-- The product of two cocycles is a cocycle. -/
lemma isCocycle2_cup {a b : I → I → X → ZMod 2} (ha : IsCocycle1 U a) (hb : IsCocycle1 U b) :
    IsCocycle2 U (cup a b) where
  cont i j l := cont2 (· * ·) ((ha.cont i j).mono fun _ hx => hx.1)
    ((hb.cont j l).mono fun _ hx => ⟨hx.1.2, hx.2⟩)
  add i j l p x hi hj hl hp := by
    simp only [cup, ← ha.add i j l x hi hj hl, ← hb.add j l p x hj hl hp]; ring

/-- Cohomologous cocycles have cohomologous products. -/
lemma cup_congr {a a' b b' : I → I → X → ZMod 2} (ha' : IsCocycle1 U a') (hb : IsCocycle1 U b)
    (h : IsCob1 U fun i j x => a i j x - a' i j x)
    (h' : IsCob1 U fun i j x => b i j x - b' i j x) :
    IsCob2 U fun i j l x => cup a b i j l x - cup a' b' i j l x := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨t, ht, h'⟩ := h'
  refine ⟨fun i j x => s i x * b i j x - a' i j x * t j x, fun i j => ?_,
    fun i j l x hi hj hl => ?_⟩
  · exact (((hs i).mono inter_subset_left).mul (hb.cont i j)).sub
      ((ha'.cont i j).mul ((ht j).mono inter_subset_right))
  · have e1 : s j x - s i x = a i j x - a' i j x := h i j x hi hj
    have e2 : t l x - t j x = b j l x - b' j l x := h' j l x hj hl
    have e3 := ha'.add i j l x hi hj hl
    have e4 := hb.add i j l x hi hj hl
    simp only [dl, cup, ← e3, ← e4]
    linear_combination b j l x * e1 + a' i j x * e2

end Cochains

/-- The product of two cocycles, on the intersections of the sets of the two covers. -/
def Cocycle1.cup (a b : Cocycle1 X (ZMod 2)) : Cocycle2 X (ZMod 2) where
  ι := a.ι × b.ι
  U p := a.U p.1 ∩ b.U p.2
  cover := a.cover.inter b.cover
  k p q s x := a.c p.1 q.1 x * b.c q.2 s.2 x
  isCocycle := isCocycle2_cup
    (a.isCocycle.comp continuous_id (V := fun p : a.ι × b.ι => a.U p.1 ∩ b.U p.2) (r := Prod.fst)
      fun _ _ hx => hx.1)
    (b.isCocycle.comp continuous_id (V := fun p : a.ι × b.ι => a.U p.1 ∩ b.U p.2) (r := Prod.snd)
      fun _ _ hx => hx.2)

/-- The cup product `H¹(X; ℤ/2) × H¹(X; ℤ/2) → H²(X; ℤ/2)`. -/
def H1.cup : H1 X (ZMod 2) → H1 X (ZMod 2) → H2 X (ZMod 2) :=
  Quotient.map₂ Cocycle1.cup fun a a' h b b' h' => by
    obtain ⟨κ, W, r, s, hW, hr, hs, h⟩ := h
    obtain ⟨κ', W', r', s', hW', hr', hs', h'⟩ := h'
    let V : κ × κ' → Set X := fun p => W p.1 ∩ W' p.2
    refine ⟨κ × κ', V, fun p => (r p.1, r' p.2), fun p => (s p.1, s' p.2), hW.inter hW',
      fun p x hx => ⟨hr _ hx.1, hr' _ hx.2⟩, fun p x hx => ⟨hs _ hx.1, hs' _ hx.2⟩, ?_⟩
    exact cup_congr
      (a'.isCocycle.comp continuous_id (V := V) (r := fun p => s p.1) fun p x hx => hs _ hx.1)
      (b.isCocycle.comp continuous_id (V := V) (r := fun p => r' p.2) fun p x hx => hr' _ hx.2)
      (h.comp continuous_id (V := V) (r := Prod.fst) fun _ _ hx => hx.1)
      (h'.comp continuous_id (V := V) (r := Prod.snd) fun _ _ hx => hx.2)

lemma H1.cup_mk (a b : Cocycle1 X (ZMod 2)) : (H1.mk a).cup (H1.mk b) = H2.mk (a.cup b) := rfl

/-- The square of `CechGroups.lean` is the cup product of `x` with itself. -/
theorem H1.cup_self (x : H1 X (ZMod 2)) : x.cup x = x.sq := by
  induction x using H1.ind with | _ a
  exact H2.mk_eq_iff.2 (Cocycle2.Rel.of_eq (fun i => (i, i)) id a.cover (fun _ _ hx => ⟨hx, hx⟩)
    (fun _ => subset_rfl) fun _ _ _ _ _ _ _ => rfl)

theorem H1.add_cup (x y z : H1 X (ZMod 2)) : (x + y).cup z = x.cup z + y.cup z := by
  induction x using H1.ind with | _ a; induction y using H1.ind with | _ b
  induction z using H1.ind with | _ c
  exact H2.mk_eq_iff.2 (Cocycle2.Rel.of_eq id (fun p => ((p.1.1, p.2), (p.1.2, p.2)))
    ((a.add b).cup c).cover (fun _ => subset_rfl) (fun _ _ hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2, hx.2⟩)
    fun _ _ _ _ _ _ _ => add_mul _ _ _)

theorem H1.cup_add (x y z : H1 X (ZMod 2)) : x.cup (y + z) = x.cup y + x.cup z := by
  induction x using H1.ind with | _ a; induction y using H1.ind with | _ b
  induction z using H1.ind with | _ c
  exact H2.mk_eq_iff.2 (Cocycle2.Rel.of_eq id (fun p => ((p.1, p.2.1), (p.1, p.2.2)))
    (a.cup (b.add c)).cover (fun _ => subset_rfl) (fun _ _ hx => ⟨⟨hx.1, hx.2.1⟩, hx.1, hx.2.2⟩)
    fun _ _ _ _ _ _ _ => mul_add _ _ _)

/-- Naturality of the cup product. -/
theorem H1.map_cup (f : C(X, Y)) (x y : H1 Y (ZMod 2)) :
    (H1.map f x).cup (H1.map f y) = H2.map f (x.cup y) := by
  induction x using H1.ind with | _ a; induction y using H1.ind with | _ b; rfl

/-- With coefficients `ℤ/2` every class is its own negative. -/
lemma H2.add_self (x : H2 X (ZMod 2)) : x + x = 0 := by
  induction x using H2.ind with | _ a
  exact H2.mk_eq_iff.2 (Cocycle2.Rel.of_eq (fun i => (i, i)) (fun _ => ⟨⟩) a.cover
    (fun _ _ hx => ⟨hx, hx⟩) (fun _ => subset_univ _) fun _ _ _ _ _ _ _ => z2_add_self _)

lemma H2.eq_of_add_eq_zero {x y : H2 X (ZMod 2)} (h : x + y = 0) : x = y := by
  rw [← add_left_inj y, h, H2.add_self]

/-! ### The connecting map is additive -/

/-- `β(x + y) = β(x) + β(y)`: the sum of two lifts to `ℤ/4` is a lift of the sum. -/
theorem H1.bock_add (x y : H1 X (ZMod 2)) : (x + y).bock = x.bock + y.bock := by
  induction x using H1.ind with | _ a; induction y using H1.ind with | _ b
  have h : ∀ (c : Cocycle1 X (ZMod 2)) (i j l : c.ι) (x : X), x ∈ c.U i → x ∈ c.U j → x ∈ c.U l →
      dl (fun i j x => lift4 (c.c i j x)) i j l x = dbl (c.bock.k i j l x) :=
    fun c => exists_isBockstein c.isCocycle fun _ _ _ _ _ => red_lift4 _
  have hk : IsBockstein (a.add b).U (a.add b).c (a.bock.add b.bock).k := by
    refine ⟨fun p q x => lift4 (a.c p.1 q.1 x) + lift4 (b.c p.2 q.2 x), fun p q => ?_,
      fun p q x _ _ => ?_, fun p q s x hp hq hs => ?_⟩
    · exact cont2 (fun s t => lift4 s + lift4 t)
        ((a.isCocycle.cont p.1 q.1).mono fun x hx => ⟨hx.1.1, hx.2.1⟩)
        ((b.isCocycle.cont p.2 q.2).mono fun x hx => ⟨hx.1.2, hx.2.2⟩)
    · rw [map_add, red_lift4, red_lift4]; rfl
    · change _ = dbl (a.bock.k p.1 q.1 s.1 x + b.bock.k p.2 q.2 s.2 x)
      rw [dbl_add, ← h a _ _ _ x hp.1 hq.1 hs.1, ← h b _ _ _ x hp.2 hq.2 hs.2]
      simp only [dl]; ring
  exact H1.bock_mk (a.add b) hk

/-- `(x + y) ⌣ (x + y) = x ⌣ x + y ⌣ y`. -/
theorem H1.sq_add (x y : H1 X (ZMod 2)) : (x + y).sq = x.sq + y.sq := by
  rw [← H1.bock_eq_sq, ← H1.bock_eq_sq, ← H1.bock_eq_sq, H1.bock_add]

/-- The cup product of two classes of degree one is commutative. It follows from the additivity of
the square. -/
theorem H1.cup_comm (x y : H1 X (ZMod 2)) : x.cup y = y.cup x := by
  refine H2.eq_of_add_eq_zero ?_
  have h := H1.sq_add x y
  rw [← H1.cup_self, H1.add_cup, H1.cup_add, H1.cup_add, H1.cup_self, H1.cup_self] at h
  have h1 : x.sq + x.cup y + (y.cup x + y.sq) = x.sq + y.sq + (x.cup y + y.cup x) := by abel
  rw [h1] at h
  exact add_eq_left.1 h

/-! ### The operation `Sq¹` in degree one -/

/-- The connecting map `β : H¹(X; ℤ/2) → H²(X; ℤ/2)` as a homomorphism. -/
def H1.bockHom : H1 X (ZMod 2) →+ H2 X (ZMod 2) where
  toFun := H1.bock
  map_zero' := by rw [H1.bock_eq_sq, H1.sq_zero]
  map_add' := H1.bock_add

/-- The operation `Sq¹ : H¹(X; ℤ/2) → H²(X; ℤ/2)`. It is defined as the connecting map of
`ℤ/2 → ℤ/4 → ℤ/2`, and `H1.Sq1_spec` proves that it satisfies the unstable axiom
`Sq¹(x) = x ⌣ x`, which determines it in this degree. Other degrees are not treated. -/
def H1.Sq1 : H1 X (ZMod 2) →+ H2 X (ZMod 2) := H1.bockHom

/-- **Proposition 3.1(1)**, `β = Sq¹` and `Sq¹(x) = x²`: in degree one the operation `Sq¹` is
additive, it is the connecting map `β` of `ℤ/2 → ℤ/4 → ℤ/2`, it is the cup square (the unstable
axiom), and `Sq¹(x) = 0` iff `x` lifts to `H¹(X; ℤ/4)`. -/
theorem H1.Sq1_spec (x y : H1 X (ZMod 2)) :
    H1.Sq1 (x + y) = H1.Sq1 x + H1.Sq1 y ∧ H1.Sq1 x = x.bock ∧ H1.Sq1 x = x.cup x ∧
      (H1.Sq1 x = 0 ↔ ∃ z : H1 X (ZMod 4), z.red = x) := by
  have h : H1.Sq1 x = x.sq := H1.bock_eq_sq x
  exact ⟨map_add _ _ _, rfl, by rw [h, H1.cup_self], by rw [h, H1.sq_eq_zero_iff]⟩

lemma H1.Sq1_eq_sq (x : H1 X (ZMod 2)) : H1.Sq1 x = x.sq := H1.bock_eq_sq x

/-- Naturality of `Sq¹`: `Sq¹(f^*x) = f^*Sq¹(x)`. -/
theorem H1.Sq1_map (f : C(X, Y)) (x : H1 Y (ZMod 2)) :
    H1.Sq1 (H1.map f x) = H2.map f (H1.Sq1 x) := by
  rw [H1.Sq1_eq_sq, H1.Sq1_eq_sq, H1.sq_map]

/-- **Proposition 3.1(1)** with its names: `[κ] = β(w₁(E)) = Sq¹(w₁(E)) = w₁(E) ⌣ w₁(E)`, for every
choice of the edge lifts. -/
theorem EdgeLift.kappaClass_eq_Sq1 {n : Type} [Fintype n] [DecidableEq n] {T : OBundle X n}
    (e : EdgeLift T) : e.kappaClass = T.w1.bock ∧ e.kappaClass = H1.Sq1 T.w1 ∧
      e.kappaClass = T.w1.cup T.w1 :=
  ⟨e.kappaClass_eq_bock, e.kappaClass_eq_bock, e.kappaClass_eq_sq.trans (H1.cup_self _).symm⟩

end HouseholderSeam
