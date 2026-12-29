/-
"The Householder Seam is the Self-Cup of the Tautological Class", Theorem 8.1, Theorem 9.1(3) and
Non-example 10.1, on covers: the pivot-sign cocycle `a` on the space of reflectors.

A statement "on no refinement" means: for every open cover `U` of `Refl m` with `U i ⊆ V_{r i}`, the
restricted cochain is not a coboundary on `U`. This is what it means that the class is not zero in
the direct limit over covers, that is, in Čech cohomology.

* `pivot_not_cob`: `a ≠ 0` for `m ≥ 2`.
* `pivot_no_lift`: for `m ≥ 3`, `a` has no lift to a `ℤ/4` cocycle on any refinement.
* `cupSq_pivot_not_cob`: for `m ≥ 3`, `a ⌣ a ≠ 0`.
* `cupSq_pivot_cob`: for `m ≤ 2`, `a ⌣ a` is a coboundary on the chart cover.
* `cocycle_refl`: for `m ≥ 2` every `ℤ/2` cocycle is cohomologous to `0` or to `a`.

The paper reads `a² ≠ 0` off the ring `H*(ℝP^{m-1}; ℤ/2) = ℤ/2[a]/(a^m)`. The proof here does not
use the ring. If `a ⌣ a` is a coboundary, then `a` lifts to `ℤ/4` (`cupSq_cob_iff`), and the lift
becomes a coboundary `b_j - b_i` on the sphere. The number `k = b_i(-x) - b_i(x)` does not depend on
`i` and is locally constant, so it is constant. Exchanging `x` and `-x` gives `2k = 0`, so `k` is
even. Modulo `2` it is the change of the sign of a coordinate, so `k` is odd.
-/
import HouseholderSeam.Sphere

namespace HouseholderSeam

open Set Topology

variable {m : ℕ} {I : Type*} {U : I → Set (Refl m)} {r : I → Fin m}

lemma z2_aux : ∀ p q s t : ZMod 2, q - p = s + t → p + s = q + t := by decide

/-- Two points of a connected sphere have the same value under a function that is given near every
point by locally constant functions `f i`, which agree on overlaps. -/
lemma const_on_sphere (hm : 2 ≤ m) {B : Type*} [TopologicalSpace B] [DiscreteTopology B]
    {V : I → Set (Sph m)} (hV : IsCover V) {f : I → Sph m → B}
    (hf : ∀ i, ContinuousOn (f i) (V i)) (h : ∀ i j x, x ∈ V i → x ∈ V j → f i x = f j x)
    {i j : I} {x y : Sph m} (hx : x ∈ V i) (hy : y ∈ V j) : f i x = f j y := by
  choose idx hidx using hV.exists_mem
  have hc : Continuous fun x => f (idx x) x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have ho := (hV.isOpen (idx x)).mem_nhds (hidx x)
    refine ((hf (idx x)).continuousAt ho).congr ?_
    filter_upwards [ho] with y hy
    exact h _ _ y hy (hidx y)
  have := (isPreconnected_univ_sph hm).constant_of_mapsTo (isDiscrete_univ_iff.2 inferInstance)
    hc.continuousOn (fun _ _ => mem_univ _) (mem_univ x) (mem_univ y)
  rw [h i _ x hx (hidx x), h j _ y hy (hidx y)]
  exact this

lemma continuousOn_sb_coord (hr : ∀ i, U i ⊆ chart (r i)) (i : I) :
    ContinuousOn (fun x : Sph m => sb (x.1 (r i))) (ax ⁻¹' U i) := by
  refine continuousOn_sb.comp ?_ fun x hx => (ax_mem_chart x _).1 (hr i hx)
  exact ((PiLp.continuous_apply 2 _ (r i)).comp continuous_subtype_val).continuousOn

lemma neg_mem {x : Sph m} {i : I} : -x ∈ ax ⁻¹' U i ↔ x ∈ ax ⁻¹' U i := by
  rw [mem_preimage, mem_preimage, ax_neg]

/-- **Theorem 8.1(1)**, `a ≠ 0`: for `m ≥ 2` the pivot-sign cocycle is not a coboundary on any
refinement of the chart cover. Otherwise there would be a global choice of the axis vector, and so a
locally constant function on the sphere that changes under `x ↦ -x`. -/
theorem pivot_not_cob (hm : 2 ≤ m) (hU : IsCover U) (hr : ∀ i, U i ⊆ chart (r i)) :
    ¬ IsCob1 U fun i j => pivot (r i) (r j) := by
  rintro ⟨b, hb, h⟩
  have hV := hU.preimage continuous_ax
  have hne : ∀ {i} {x : Sph m}, ax x ∈ U i → x.1 (r i) ≠ 0 := fun hx =>
    (ax_mem_chart _ _).1 (hr _ hx)
  have key : ∀ {i j} {x y : Sph m}, x ∈ ax ⁻¹' U i → y ∈ ax ⁻¹' U j →
      b i (ax x) + sb (x.1 (r i)) = b j (ax y) + sb (y.1 (r j)) := by
    intro i j x y hx hy
    refine const_on_sphere hm hV (f := fun i x => b i (ax x) + sb (x.1 (r i))) (fun i => ?_)
      (fun i j x hi hj => ?_) hx hy
    · exact ((hb i).comp continuous_ax.continuousOn fun _ hx => hx).add
        (continuousOn_sb_coord hr i)
    · have e : b j (ax x) - b i (ax x) = pivot (r i) (r j) (ax x) := h i j (ax x) hi hj
      rw [pivot_ax (hne hi) (hne hj)] at e
      exact z2_aux _ _ _ _ e
  let x : Sph m := Sph.mk (Pi.single ⟨0, by omega⟩ 1) (by simp)
  obtain ⟨i, hi⟩ := hV.exists_mem x
  have e := key (neg_mem.2 hi) hi
  rw [ax_neg, add_right_inj] at e
  have e' : sb (-(x.1 (r i))) = sb (x.1 (r i)) := e
  rw [sb_neg (hne hi)] at e'
  exact one_ne_zero (add_eq_left.1 e')

/-- **Theorem 9.1(3)**: for `m ≥ 3` the pivot-sign cocycle does not lift to a cocycle with values in
`ℤ/4`, on any refinement of the chart cover. -/
theorem pivot_no_lift (hm : 3 ≤ m) (hU : IsCover U) (hr : ∀ i, U i ⊆ chart (r i)) :
    ¬ ∃ c : I → I → Refl m → ZMod 4, IsCocycle1 U c ∧
      ∀ i j x, x ∈ U i → x ∈ U j → red (c i j x) = pivot (r i) (r j) x := by
  rintro ⟨c, hc, h⟩
  have hV := hU.preimage continuous_ax
  have hne : ∀ {i} {x : Sph m}, ax x ∈ U i → x.1 (r i) ≠ 0 := fun hx =>
    (ax_mem_chart _ _).1 (hr _ hx)
  obtain ⟨b, hb, e⟩ := isCob1_sphere hm hV
    (hc.comp continuous_ax (V := fun i => ax ⁻¹' U i) (r := id) fun _ => subset_rfl)
  simp only [id] at e
  -- the sum of the solution mod 2 and of the sign bit is constant
  have h1 : ∀ {i j} {x y : Sph m}, x ∈ ax ⁻¹' U i → y ∈ ax ⁻¹' U j →
      red (b i x) + sb (x.1 (r i)) = red (b j y) + sb (y.1 (r j)) := by
    intro i j x y hx hy
    refine const_on_sphere (by omega) hV (f := fun i x => red (b i x) + sb (x.1 (r i)))
      (fun i => ?_) (fun i j x hi hj => ?_) hx hy
    · exact (cont1 red (hb i)).add (continuousOn_sb_coord hr i)
    · have e1 := congrArg red (e i j x hi hj)
      rw [map_sub, h i j _ hi hj, pivot_ax (hne hi) (hne hj)] at e1
      exact z2_aux _ _ _ _ e1
  -- the change of the solution under `x ↦ -x` is constant
  have h2 : ∀ {i j} {x y : Sph m}, x ∈ ax ⁻¹' U i → y ∈ ax ⁻¹' U j →
      b i (-x) - b i x = b j (-y) - b j y := by
    intro i j x y hx hy
    refine const_on_sphere (by omega) hV (f := fun i x => b i (-x) - b i x)
      (fun i => ?_) (fun i j x hi hj => ?_) hx hy
    · exact ((hb i).comp continuous_neg.continuousOn fun x hx => neg_mem.2 hx).sub (hb i)
    · have e1 := e i j x hi hj
      have e2 := e i j (-x) (neg_mem.2 hi) (neg_mem.2 hj)
      rw [ax_neg, ← e1] at e2
      linear_combination -e2
  let x : Sph m := Sph.mk (Pi.single ⟨0, by omega⟩ 1) (by simp)
  obtain ⟨i, hi⟩ := hV.exists_mem x
  have e1 := h1 (neg_mem.2 hi) hi
  have e2 := h2 (neg_mem.2 hi) hi
  have e3 : sb ((-x).1 (r i)) = sb (x.1 (r i)) + 1 := sb_neg (hne hi)
  rw [e3] at e1
  rw [neg_neg] at e2
  revert e1 e2
  generalize b i x = p
  generalize b i (-x) = q
  generalize sb (x.1 (r i)) = s
  revert p q s; decide

/-- **Theorem 8.1(2)** and **Theorem 9.1(3)**, `a² ≠ 0`: for `m ≥ 3` the Alexander-Whitney square of
the pivot-sign cocycle is not a coboundary on any refinement of the chart cover. -/
theorem cupSq_pivot_not_cob (hm : 3 ≤ m) (hU : IsCover U) (hr : ∀ i, U i ⊆ chart (r i)) :
    ¬ IsCob2 U (cupSq fun i j => pivot (r i) (r j)) := fun h =>
  pivot_no_lift hm hU hr ((cupSq_cob_iff
    ((isCocycle1_pivot m).comp continuous_id (V := U) (r := r) hr)).1 h)

/-- For `m ≤ 2` the pivot-sign cocycle lifts to a `ℤ/4` cocycle on the chart cover. -/
theorem pivot_lift (hm : m ≤ 2) : ∃ c : Fin m → Fin m → Refl m → ZMod 4,
    IsCocycle1 chart c ∧ ∀ i j x, x ∈ chart i → x ∈ chart j → red (c i j x) = pivot i j x := by
  have hp := isCocycle1_pivot m
  refine ⟨fun i j x => if i = j then 0 else if i < j then lift4 (pivot i j x)
    else -lift4 (pivot i j x), ⟨fun i j => ?_, fun i j l x hi hj hl => ?_⟩, fun i j x hi hj => ?_⟩
  · split_ifs
    · exact continuousOn_const
    · exact cont1 lift4 (hp.cont i j)
    · exact cont1 (fun t => -lift4 t) (hp.cont i j)
  · have h1 : pivot j i x = pivot i j x := by
      rw [hp.symm hi hj]; generalize pivot i j x = t; revert t; decide
    interval_cases m
    · exact i.elim0
    · fin_cases i; fin_cases j; fin_cases l; simp
    · fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
  · beta_reduce
    split_ifs with h1
    · subst h1; rw [map_zero, hp.self hi]
    · exact red_lift4 _
    · rw [map_neg, red_lift4]; generalize pivot i j x = t; revert t; decide

/-- **Non-example 10.1** and the last clause of **Theorem 8.1**, `a² = 0` for `m = 2`. The statement
covers `m ≤ 2`; for `m = 1` there is one reflector, and for `m = 0` there is none. -/
theorem cupSq_pivot_cob (hm : m ≤ 2) :
    IsCob2 (chart : Fin m → Set (Refl m)) (cupSq pivot) :=
  (cupSq_cob_iff (isCocycle1_pivot m)).2 (pivot_lift hm)

/-! ### Every cocycle on the space of reflectors -/

/-- Functions on the sphere that are invariant under `x ↦ -x` descend to `Refl m`. -/
lemma exists_descent {B : Type*} [TopologicalSpace B] {U : I → Set (Refl m)}
    (hU : ∀ i, IsOpen (U i)) {f : I → Sph m → B} (hf : ∀ i, ContinuousOn (f i) (ax ⁻¹' U i))
    (h : ∀ i x, x ∈ ax ⁻¹' U i → f i (-x) = f i x) :
    ∃ g : I → Refl m → B, (∀ i, ContinuousOn (g i) (U i)) ∧
      ∀ i x, x ∈ ax ⁻¹' U i → g i (ax x) = f i x := by
  choose s hs using (surjective_ax (m := m))
  have key : ∀ i x, x ∈ ax ⁻¹' U i → f i (s (ax x)) = f i x := by
    intro i x hx
    rcases ax_eq_iff.1 (hs (ax x)).symm with h1 | h1
    · rw [h1]
    · rw [h1, h i x hx]
  refine ⟨fun i H => f i (s H), fun i => ?_, key⟩
  rw [isQuotientMap_ax.continuousOn_isOpen_iff (hU i)]
  exact (hf i).congr fun x hx => key i x hx

/-- **Theorem 8.1(1)**, "the generator of `H¹(ℝP^{m-1}; ℤ/2)`": for `m ≥ 2` every locally constant
`ℤ/2` cocycle on an open cover `U` of the space of reflectors is a coboundary on `U`, or differs
from the pivot-sign cocycle by a coboundary on the common refinement `U_i ∩ V_l`. -/
theorem cocycle_refl (hm : 2 ≤ m) (hU : IsCover U) {c : I → I → Refl m → ZMod 2}
    (hc : IsCocycle1 U c) :
    IsCob1 U c ∨ IsCob1 (fun p : I × Fin m => U p.1 ∩ chart p.2)
      fun p q x => c p.1 q.1 x - pivot p.2 q.2 x := by
  have hV := hU.preimage continuous_ax
  obtain ⟨b, hb, e⟩ : IsCob1 (fun i => ax ⁻¹' U i) fun i j x => c i j (ax x) := by
    rcases hm.lt_or_eq with h | rfl
    · exact isCob1_sphere h hV
        (hc.comp continuous_ax (V := fun i => ax ⁻¹' U i) (r := id) fun _ => subset_rfl)
    · exact isCob1_circle hU hc
  have h2 : ∀ {i j} {x y : Sph m}, x ∈ ax ⁻¹' U i → y ∈ ax ⁻¹' U j →
      b i (-x) - b i x = b j (-y) - b j y := by
    intro i j x y hx hy
    refine const_on_sphere hm hV (f := fun i x => b i (-x) - b i x)
      (fun i => ?_) (fun i j x hi hj => ?_) hx hy
    · exact ((hb i).comp continuous_neg.continuousOn fun x hx => neg_mem.2 hx).sub (hb i)
    · have e1 : b j x - b i x = c i j (ax x) := e i j x hi hj
      have e2 : b j (-x) - b i (-x) = c i j (ax (-x)) :=
        e i j (-x) (neg_mem.2 hi) (neg_mem.2 hj)
      rw [ax_neg, ← e1] at e2
      linear_combination -e2
  let x₀ : Sph m := Sph.mk (Pi.single ⟨0, by omega⟩ 1) (by simp)
  obtain ⟨i₀, hi₀⟩ := hV.exists_mem x₀
  rcases z2_cases (b i₀ (-x₀) - b i₀ x₀) with hk | hk
  · left
    obtain ⟨g, hg, hg'⟩ := exists_descent hU.isOpen hb fun i x hx => by
      rw [← sub_eq_zero, h2 hx hi₀, hk]
    refine ⟨g, hg, fun i j H hi hj => ?_⟩
    obtain ⟨x, rfl⟩ := surjective_ax H
    rw [hg' i x hi, hg' j x hj, e i j x hi hj]
  · right
    have hW := hU.inter (isCover_chart m)
    obtain ⟨g, hg, hg'⟩ := exists_descent hW.isOpen
      (f := fun (p : I × Fin m) x => b p.1 x + sb (x.1 p.2))
      (fun p => ((hb p.1).mono fun x hx => hx.1).add
        ((continuousOn_sb_coord (r := id) (U := chart) (fun _ => subset_rfl) p.2).mono
          fun x hx => hx.2))
      (fun p x hx => by
        have h3 : sb ((-x).1 p.2) = sb (x.1 p.2) + 1 := sb_neg ((ax_mem_chart x _).1 hx.2)
        have h4 := (h2 hx.1 hi₀).trans hk
        have h5 := z2_add_self 1
        simp only [h3]
        linear_combination h4 + h5)
    refine ⟨g, hg, fun p q H hp hq => ?_⟩
    obtain ⟨x, rfl⟩ := surjective_ax H
    have e1 : b q.1 x - b p.1 x = c p.1 q.1 (ax x) := e p.1 q.1 x hp.1 hq.1
    have e2 := z2_add_self (sb (x.1 q.2))
    rw [hg' p x hp, hg' q x hq]
    change _ = c p.1 q.1 (ax x) - pivot p.2 q.2 (ax x)
    rw [pivot_ax ((ax_mem_chart x _).1 hp.2) ((ax_mem_chart x _).1 hq.2)]
    linear_combination e1 + e2

end HouseholderSeam
