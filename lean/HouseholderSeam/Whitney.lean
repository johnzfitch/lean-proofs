/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(2), the sentence
that the Whitney formula gives `w₂(E ⊕ E) = w₁(E) ⌣ w₁(E)`.

The file defines isomorphisms and direct sums of Euclidean bundles that are given by transition
functions, and proves `w₁(E ⊕ E') = w₁(E) + w₁(E')` (`OBundle.w1_sum`). The deduction of the paper
is `w2_double_of_whitney`: every assignment `w₂` that is invariant under isomorphisms and satisfies
the Whitney formula `w₂(E ⊕ E') = w₂(E) + w₁(E) ⌣ w₁(E') + w₂(E')` has `w₂(E ⊕ E) = w₁(E)²`,
because `2 w₂(E) = 0`. The Whitney formula is a hypothesis there. `StiefelWhitney.lean` defines `w₂`
and proves the formula for it.
-/
import HouseholderSeam.DoubleCover
import HouseholderSeam.Steenrod

namespace HouseholderSeam

open Matrix Set Topology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

/-! ### The principal bundle and isomorphisms -/

open Classical in
/-- An orthogonal matrix as an element of the group `O(n)`; for other matrices the value is `1`. -/
noncomputable def toO (A : Matrix n n ℝ) : orthogonalGroup n ℝ :=
  if h : A ∈ orthogonalGroup n ℝ then ⟨A, h⟩ else 1

lemma toO_coe {A : Matrix n n ℝ} (h : A ∈ orthogonalGroup n ℝ) : (toO A).1 = A := by
  rw [toO, dite_eq_left h]

lemma continuousOn_toO {s : Set X} {A : X → Matrix n n ℝ} (hA : ContinuousOn A s)
    (h : ∀ x ∈ s, A x ∈ orthogonalGroup n ℝ) : ContinuousOn (fun x => toO (A x)) s :=
  IsInducing.subtypeVal.continuousOn_iff.2 (hA.congr fun x hx => toO_coe (h x hx))

/-- The principal `O(n)`-bundle with the transition functions of the Euclidean bundle `T`. -/
noncomputable def OBundle.frames (T : OBundle X n) : GBundle X (orthogonalGroup n ℝ) where
  ι := T.ι
  U := T.U
  cover := T.cover
  g i j x := toO (T.g i j x)
  cont i j := continuousOn_toO (T.cont i j) fun x hx => T.orth i j x hx.1 hx.2
  mul i j l x hi hj hl := Subtype.ext (by
    rw [Submonoid.coe_mul, toO_coe (T.orth i j x hi hj), toO_coe (T.orth j l x hj hl),
      toO_coe (T.orth i l x hi hl), T.mul i j l x hi hj hl])

lemma OBundle.frames_g (T : OBundle X n) {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    (T.frames.g i j x).1 = T.g i j x := toO_coe (T.orth i j x hi hj)

/-- An isomorphism of Euclidean bundles: on a common refinement of the covers it is given in the
frames by continuous functions `h_i : W_i → O(n)` with `h_i g_{ij} = g'_{ij} h_j`. -/
def OBundle.Iso (T T' : OBundle X n) : Prop := GBundle.Iso T.frames T'.frames

/-- Isomorphic bundles have the same class `w₁`. -/
theorem OBundle.w1_congr {T T' : OBundle X n} (h : T.Iso T') : T.w1 = T'.w1 := by
  obtain ⟨κ, W, r, s, h, hW, hr, hs, hc, e⟩ := h
  refine (T.w1_eq_iff T').2 ⟨κ, W, r, s, fun k x => (h k x).1.det, hW, hr, hs, fun k => ?_,
    fun k x _ h0 => ?_, fun i j x hi hj => ?_⟩
  · exact (continuous_subtype_val.matrix_det).comp_continuousOn (hc k)
  · change (h k x).1.det = 0 at h0
    rcases det_orth (h k x).2 with h1 | h1 <;> rw [h1] at h0 <;> norm_num at h0
  · have h1 := congrArg (fun A : orthogonalGroup n ℝ => A.1.det) (e i j x hi hj)
    simp only [Submonoid.coe_mul, det_mul] at h1
    rwa [T.frames_g (hr i hi) (hr j hj), T'.frames_g (hs i hi) (hs j hj)] at h1

/-! ### The direct sum -/

/-- The direct sum `E ⊕ E'`, with the transition functions `diag(g, g')` on the intersections of the
sets of the two covers. -/
def OBundle.sum (T : OBundle X n) (T' : OBundle X n') : OBundle X (n ⊕ n') where
  ι := T.ι × T'.ι
  U p := T.U p.1 ∩ T'.U p.2
  cover := T.cover.inter T'.cover
  g p q x := fromBlocks (T.g p.1 q.1 x) 0 0 (T'.g p.2 q.2 x)
  cont p q := by
    have h : ContinuousOn (T.g p.1 q.1) ((T.U p.1 ∩ T'.U p.2) ∩ (T.U q.1 ∩ T'.U q.2)) :=
      (T.cont p.1 q.1).mono fun x hx => ⟨hx.1.1, hx.2.1⟩
    have h' : ContinuousOn (T'.g p.2 q.2) ((T.U p.1 ∩ T'.U p.2) ∩ (T.U q.1 ∩ T'.U q.2)) :=
      (T'.cont p.2 q.2).mono fun x hx => ⟨hx.1.2, hx.2.2⟩
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    rcases a with a | a <;> rcases b with b | b
    · exact continuousOn_pi.1 (continuousOn_pi.1 h a) b
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_pi.1 (continuousOn_pi.1 h' a) b
  orth p q x hp hq := by
    have h := (mem_orthogonalGroup_iff n ℝ).1 (T.orth p.1 q.1 x hp.1 hq.1)
    have h' := (mem_orthogonalGroup_iff n' ℝ).1 (T'.orth p.2 q.2 x hp.2 hq.2)
    rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
    simp [h, h']
  mul p q s x hp hq hs := by
    rw [fromBlocks_multiply]
    simp [T.mul _ _ _ x hp.1 hq.1 hs.1, T'.mul _ _ _ x hp.2 hq.2 hs.2]

/-- `w₁(E ⊕ E') = w₁(E) + w₁(E')`. -/
theorem OBundle.w1_sum (T : OBundle X n) (T' : OBundle X n') : (T.sum T').w1 = T.w1 + T'.w1 :=
  H1.mk_eq_iff.2 (Cocycle1.Rel.of_eq id id (T.sum T').cover (fun _ => subset_rfl)
    (fun _ => subset_rfl) fun i j x hi hj => pm_injective (by
      change pm ((T.sum T').bit i j x) = pm (T.bit i.1 j.1 x + T'.bit i.2 j.2 x)
      rw [(T.sum T').pm_bit hi hj, pm_add, T.pm_bit hi.1 hj.1, T'.pm_bit hi.2 hj.2]
      exact det_fromBlocks_zero₂₁ _ _ _))

/-- The bundle `E ⊕ E` of `Bundle.lean` is the direct sum of `E` with itself. -/
theorem OBundle.double_iso_sum (T : OBundle X n) : T.double.Iso (T.sum T) :=
  .of_eq id (fun i => (i, i)) T.cover (fun _ => subset_rfl) (fun _ _ hx => ⟨hx, hx⟩)
    fun _ _ _ _ _ => rfl

/-! ### The deduction from the Whitney formula -/

/-- A second Stiefel-Whitney class on `X`, given by two of its properties: a class `w₂(E)` for every
Euclidean bundle `E` over `X` which depends only on the isomorphism class of `E` and satisfies the
Whitney formula. -/
structure WhitneyClasses (X : Type u) [TopologicalSpace X] where
  /-- the class `w₂(E)` -/
  w2 : ∀ {n : Type} [Fintype n] [DecidableEq n], OBundle X n → H2 X (ZMod 2)
  congr : ∀ {n : Type} [Fintype n] [DecidableEq n] {T T' : OBundle X n}, T.Iso T' → w2 T = w2 T'
  whitney : ∀ {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (T : OBundle X n) (T' : OBundle X n'), w2 (T.sum T') = w2 T + T.w1.cup T'.w1 + w2 T'

/-- **Proposition 3.1(2)**, "by the Whitney formula": if `w₂` satisfies the Whitney formula, then
`w₂(E ⊕ E) = w₁(E) ⌣ w₁(E) = β(w₁(E))`. The Whitney formula is a hypothesis of this theorem (it is a
field of `WhitneyClasses`). The statement without this hypothesis is `OBundle.w2_double`. -/
theorem w2_double_of_whitney (W : WhitneyClasses X) (T : OBundle X n) :
    W.w2 T.double = T.w1.sq ∧ W.w2 T.double = T.w1.bock := by
  have h : W.w2 T.double = T.w1.sq := by
    rw [W.congr T.double_iso_sum, W.whitney, H1.cup_self, add_right_comm, H2.add_self, zero_add]
  exact ⟨h, h.trans (H1.bock_eq_sq _).symm⟩

end HouseholderSeam
