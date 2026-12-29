/-
"The Householder Seam is the Self-Cup of the Tautological Class", Corollary 10.1: cocycles on the
edges of an oriented triangulated surface.

A cocycle modulo `n` on the edges of a closed oriented triangulated surface is the reduction of an
integral cocycle (`TriSurface.exists_integral_lift`). This is the combinatorial form of the fact that
`H²(Σ; ℤ)` has no torsion. The proof lifts the cocycle to an antisymmetric function `b` on the directed edges
with integral values. Its sum around an oriented triangle is `n e`. The sum of `n e` over all
triangles of a component is zero, because every edge occurs twice, with opposite directions. So the
sum of `e` is zero, and `e` can be moved along paths of neighbouring triangles until it is the
coboundary of an antisymmetric function `g` (`exists_flow`). Then `b - n g` is a cocycle.

`exists_flow` is stated for a finite set `D` with two permutations. For a surface `D` is the set of
the oriented triangles with a marked first vertex, `ρ` moves the mark, and `τ` goes to the triangle
on the other side of the first edge.
-/
import HouseholderSeam.TriangulatedSurface
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

namespace HouseholderSeam

open Finset

/-- Let `ρ` and `τ` be permutations of a finite set with `ρ³ = 1` and `τ² = 1`, let `b` change its
sign under `τ`, and let the coboundary `b + b ∘ ρ + b ∘ ρ²` of `b` be `n` times the coboundary of a
function `f`, `n ≠ 0`. Then the coboundary of `f` is the coboundary of a function `g` that changes
its sign under `τ`. -/
theorem exists_flow {D : Type*} [Finite D] (ρ τ : D ≃ D) (hρ : ∀ d, ρ (ρ (ρ d)) = d)
    (hτ : ∀ d, τ (τ d) = d) {n : ℤ} (hn : n ≠ 0) {b f : D → ℤ} (hb : ∀ d, b (τ d) = -b d)
    (h : ∀ d, b d + b (ρ d) + b (ρ (ρ d)) = n * (f d + f (ρ d) + f (ρ (ρ d)))) :
    ∃ g : D → ℤ, (∀ d, g (τ d) = -g d) ∧
      ∀ d, g d + g (ρ d) + g (ρ (ρ d)) = f d + f (ρ d) + f (ρ (ρ d)) := by
  classical
  have := Fintype.ofFinite D
  let N : AddSubgroup (D → ℤ) :=
    { carrier := {f | ∃ g : D → ℤ, (∀ d, g (τ d) = -g d) ∧
        ∀ d, g d + g (ρ d) + g (ρ (ρ d)) = f d + f (ρ d) + f (ρ (ρ d))}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨g, h1, h2⟩ ⟨g', h1', h2'⟩
        refine ⟨g + g', fun d => ?_, fun d => ?_⟩
        · simp only [Pi.add_apply, h1, h1']; ring
        · simp only [Pi.add_apply]; linear_combination h2 d + h2' d
      neg_mem' := by
        rintro _ ⟨g, h1, h2⟩
        refine ⟨-g, fun d => ?_, fun d => ?_⟩
        · simp only [Pi.neg_apply, h1]
        · simp only [Pi.neg_apply]; linear_combination -h2 d }
  let s : Setoid D :=
    { r := fun d d' => (Pi.single d 1 - Pi.single d' 1 : D → ℤ) ∈ N
      iseqv := ⟨fun d => by rw [sub_self]; exact N.zero_mem,
        fun h => by rw [← neg_sub]; exact N.neg_mem h,
        fun h h' => by rw [← sub_add_sub_cancel]; exact N.add_mem h h'⟩ }
  have hsτ : ∀ d, s (τ d) d := fun d => by
    refine ⟨Pi.single (τ d) 1 - Pi.single d 1, fun x => ?_, fun x => rfl⟩
    have h1 : τ x = τ d ↔ x = d := τ.injective.eq_iff
    have h2 : τ x = d ↔ x = τ d := ⟨fun h => by rw [← h, hτ], fun h => by rw [h, hτ]⟩
    simp only [Pi.sub_apply, Pi.single_apply, h1, h2]; ring
  have hsρ : ∀ d, s (ρ d) d := fun d => by
    refine ⟨0, by simp, fun x => ?_⟩
    have h1 : ∀ x, ρ x = ρ d ↔ x = d := fun x => ρ.injective.eq_iff
    have h2 : x = ρ d ↔ ρ (ρ x) = d := ⟨fun h => by rw [h, hρ], fun h => by rw [← h, hρ]⟩
    simp only [Pi.sub_apply, Pi.single_apply, h1, h2, Pi.zero_apply]; ring
  -- the sum over a class
  let S : Quotient s → (D → ℤ) → ℤ := fun q f => ∑ d, if Quotient.mk s d = q then f d else 0
  have hS : ∀ (σ : D ≃ D), (∀ d, s (σ d) d) → ∀ q f, S q (fun d => f (σ d)) = S q f := by
    intro σ hσ q f
    have h1 := σ.sum_comp fun d => if Quotient.mk s d = q then f d else 0
    refine Eq.trans (sum_congr rfl fun d _ => ?_) h1
    rw [show Quotient.mk s (σ d) = Quotient.mk s d from Quotient.sound (hσ d)]
  have hadd : ∀ q f g, S q (fun d => f d + g d) = S q f + S q g := fun q f g => by
    simp only [S, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => by split_ifs <;> simp
  have hmul : ∀ q (c : ℤ) f, S q (fun d => c * f d) = c * S q f := fun q c f => by
    simp only [S, mul_sum]
    exact sum_congr rfl fun d _ => by split_ifs <;> simp
  have h3 : ∀ q f, S q (fun d => f d + f (ρ d) + f (ρ (ρ d))) = 3 * S q f := fun q f => by
    rw [hadd q (fun d => f d + f (ρ d)), hadd, hS ρ hsρ q fun d => f (ρ d), hS ρ hsρ]; ring
  have hSb : ∀ q, S q b = 0 := fun q => by
    have h1 := hS τ hsτ q b
    have h2 := hmul q (-1) b
    simp only [hb] at h1
    simp only [neg_one_mul, h1] at h2
    linarith
  have hSf : ∀ q, S q f = 0 := fun q => by
    have h1 := h3 q b
    simp only [h] at h1
    rw [hmul, h3, hSb, mul_zero] at h1
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact absurd h1 hn
    · linarith
  -- a function with sum zero on every class is a combination of moves
  have key : f = ∑ d, f d • (Pi.single d 1 - Pi.single (Quotient.mk s d).out 1 : D → ℤ) := by
    have h1 : ∑ d, f d • (Pi.single (Quotient.mk s d).out 1 : D → ℤ) = 0 := by
      rw [← sum_fiberwise univ (Quotient.mk s)]
      refine sum_eq_zero fun q _ => ?_
      rw [sum_filter]
      have h2 : ∀ d, (if Quotient.mk s d = q then
          f d • (Pi.single (Quotient.mk s d).out 1 : D → ℤ) else 0) =
          (if Quotient.mk s d = q then f d else 0) • (Pi.single q.out 1 : D → ℤ) := fun d => by
        split_ifs with h
        · rw [h]
        · rw [zero_smul]
      rw [sum_congr rfl fun d _ => h2 d, ← sum_smul]
      exact (congrArg (· • (Pi.single q.out 1 : D → ℤ)) (hSf q)).trans (zero_smul _ _)
    simp only [smul_sub, sum_sub_distrib, h1, sub_zero]
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  have hf : f ∈ N := by
    rw [key]
    refine N.sum_mem fun d _ => N.zsmul_mem ?_ _
    exact s.symm (Quotient.mk_out (s := s) d)
  exact hf

namespace TriSurface

universe u

variable {V : Type u} [DecidableEq V] {K : TriSurface V}

namespace Orientation

variable (o : K.Orientation)

/-- The oriented triangles with a marked first vertex. -/
abbrev Dart : Type u := {p : V × V × V // o.pos p.1 p.2.1 p.2.2}

/-- The next vertex becomes the first vertex. -/
def rotate : Equiv.Perm o.Dart where
  toFun p := ⟨(p.1.2.1, p.1.2.2, p.1.1), o.rot _ _ _ p.2⟩
  invFun p := ⟨(p.1.2.2, p.1.1, p.1.2.1), o.rot _ _ _ (o.rot _ _ _ p.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The triangle on the other side of the first edge. -/
noncomputable def cross (p : o.Dart) : o.Dart :=
  ⟨(p.1.2.1, p.1.1, (o.exists_opposite p.2).choose), (o.exists_opposite p.2).choose_spec⟩

lemma ext {p q : o.Dart} (h1 : p.1.1 = q.1.1) (h2 : p.1.2.1 = q.1.2.1) : p = q := by
  obtain ⟨⟨u, v, w⟩, h⟩ := p
  obtain ⟨⟨u', v', w'⟩, h'⟩ := q
  obtain rfl : u = u' := h1
  obtain rfl : v = v' := h2
  obtain rfl : w = w' := o.unique h h'
  rfl

lemma cross_cross (p : o.Dart) : o.cross (o.cross p) = p := o.ext rfl rfl

end Orientation

/-- **Corollary 10.1**, the combinatorial step: let `k` be a cocycle modulo `n` on the edges of a
closed oriented triangulated surface, that is, `k u v + k v w = k u w` for the vertices `u, v, w` of
a triangle, equal or not. Then `k` is the reduction of a cocycle with values in `ℤ`. -/
theorem exists_integral_lift [Finite V] (hK : K.Orientable) {n : ℕ} [NeZero n]
    {k : V → V → ZMod n}
    (hk : ∀ t ∈ K.tri, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, k u v + k v w = k u w) :
    ∃ l : V → V → ℤ,
      (∀ t ∈ K.tri, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, l u v + l v w = l u w) ∧
      ∀ t ∈ K.tri, ∀ u ∈ t, ∀ v ∈ t, (l u v : ZMod n) = k u v := by
  classical
  obtain ⟨o⟩ := hK
  obtain ⟨N, ⟨num⟩⟩ := Finite.exists_equiv_fin V
  have hself : ∀ t ∈ K.tri, ∀ u ∈ t, k u u = 0 := fun t ht u hu => by
    simpa using hk t ht u hu u hu u hu
  have hsymm : ∀ t ∈ K.tri, ∀ u ∈ t, ∀ v ∈ t, k v u = -k u v := fun t ht u hu v hv => by
    have h1 := hk t ht u hu v hv u hu
    rw [hself t ht u hu] at h1
    linear_combination h1
  -- an antisymmetric integral lift
  let b : V → V → ℤ := fun u v => if num u < num v then (k u v).val else
    if num v < num u then -(k v u).val else 0
  have hb : ∀ u v, b v u = -b u v := fun u v => by
    rcases lt_trichotomy (num u) (num v) with h | h | h <;> simp [b, h, h.not_gt]
  have hbk : ∀ t ∈ K.tri, ∀ u ∈ t, ∀ v ∈ t, (b u v : ZMod n) = k u v := fun t ht u hu v hv => by
    rcases lt_trichotomy (num u) (num v) with h | h | h
    · simp [b, h]
    · obtain rfl := num.injective h
      simp [b, hself t ht u hu]
    · simp [b, h, h.not_gt, hsymm t ht u hu v hv]
  -- its sum around a triangle is divisible by `n`
  let e : V → V → V → ℤ := fun u v w => (b u v + b v w + b w u) / n
  have he : ∀ u v w, o.pos u v w → n * e u v w = b u v + b v w + b w u := fun u v w h => by
    have ht := o.mem _ _ _ h
    have hu : u ∈ ({u, v, w} : Finset V) := by simp
    have hv : v ∈ ({u, v, w} : Finset V) := by simp
    have hw : w ∈ ({u, v, w} : Finset V) := by simp
    refine Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 ?_)
    push_cast
    rw [hbk _ ht u hu v hv, hbk _ ht v hv w hw, hbk _ ht w hw u hu, hk _ ht u hu v hv w hw,
      hsymm _ ht u hu w hw]
    ring
  -- put `e` on the dart whose first vertex is the smallest
  let f : o.Dart → ℤ := fun p =>
    if num p.1.1 < num p.1.2.1 ∧ num p.1.1 < num p.1.2.2 then e p.1.1 p.1.2.1 p.1.2.2 else 0
  have hf : ∀ p, f p + f (o.rotate p) + f (o.rotate (o.rotate p)) =
      e p.1.1 p.1.2.1 p.1.2.2 := by
    rintro ⟨⟨u, v, w⟩, h⟩
    obtain ⟨h1, h2, h3⟩ := ne_of_mem (o.mem _ _ _ h)
    have h1 : num u ≠ num v := num.injective.ne h1
    have h2 : num u ≠ num w := num.injective.ne h2
    have h3 : num v ≠ num w := num.injective.ne h3
    have e1 : e v w u = e u v w := by simp only [e]; congr 1; ring
    have e2 : e w u v = e u v w := by simp only [e]; congr 1; ring
    simp only [f, Orientation.rotate, Equiv.coe_fn_mk, e1, e2]
    split_ifs <;> first | (exfalso; omega) | simp
  obtain ⟨g, hg, hg'⟩ := exists_flow o.rotate ⟨o.cross, o.cross, o.cross_cross, o.cross_cross⟩
    (fun _ => rfl) o.cross_cross (n := n) (Int.natCast_ne_zero.2 (NeZero.ne n))
    (b := fun p => b p.1.1 p.1.2.1) (f := f) (fun p => hb _ _)
    fun p => by rw [hf, he _ _ _ p.2]; rfl
  -- `g` as an antisymmetric function on the pairs of vertices
  let g' : V → V → ℤ := fun u v => if h : ∃ w, o.pos u v w then g ⟨(u, v, h.choose), h.choose_spec⟩
    else 0
  have hg1 : ∀ u v w (h : o.pos u v w), g' u v = g ⟨(u, v, w), h⟩ := fun u v w h => by
    have h' : ∃ w, o.pos u v w := ⟨w, h⟩
    rw [show g' u v = _ from dite_eq_left h']
    exact congrArg g (o.ext rfl rfl)
  have hg2 : ∀ u v, g' v u = -g' u v := fun u v => by
    by_cases h : ∃ w, o.pos u v w
    · obtain ⟨w, h⟩ := h
      obtain ⟨z, h'⟩ := o.exists_opposite h
      rw [hg1 _ _ _ h, hg1 _ _ _ h', ← hg]
      exact congrArg g (o.ext rfl rfl)
    · have h' : ¬ ∃ w, o.pos v u w := fun ⟨w, h'⟩ => h (o.exists_opposite h')
      rw [show g' u v = 0 from dite_eq_right h, show g' v u = 0 from dite_eq_right h', neg_zero]
  have hg3 : ∀ u v w, o.pos u v w → g' u v + g' v w + g' w u = e u v w := fun u v w h => by
    rw [hg1 _ _ _ h, hg1 _ _ _ (o.rot _ _ _ h), hg1 _ _ _ (o.rot _ _ _ (o.rot _ _ _ h))]
    exact (hg' ⟨(u, v, w), h⟩).trans (hf _)
  -- the corrected lift
  let l : V → V → ℤ := fun u v => b u v - n * g' u v
  have hl : ∀ u v, l v u = -l u v := fun u v => by simp only [l, hb u v, hg2 u v]; ring
  have hl0 : ∀ u, l u u = 0 := fun u => by have := hl u u; omega
  have hl3 : ∀ u v w, o.pos u v w → l u v + l v w + l w u = 0 := fun u v w h => by
    simp only [l]; linear_combination (n : ℤ) * -hg3 u v w h - he u v w h
  refine ⟨l, fun t ht u hu v hv w hw => ?_, fun t ht u hu v hv => ?_⟩
  · rcases eq_or_ne u v with rfl | h1
    · rw [hl0, zero_add]
    rcases eq_or_ne v w with rfl | h2
    · rw [hl0, add_zero]
    rcases eq_or_ne u w with rfl | h3
    · rw [hl0, hl u v]; ring
    have h := eq_of_mem ht hu hv hw h1 h3 h2
    rw [← h] at ht
    by_cases hp : o.pos u v w
    · linear_combination hl3 u v w hp - hl u w
    · have := hl3 v u w ((o.swap u v w ht).2 hp)
      linear_combination -this + hl u v + hl v w
  · simp only [l]
    push_cast
    rw [hbk t ht u hu v hv, ZMod.natCast_self, zero_mul, sub_zero]

end TriSurface

end HouseholderSeam
