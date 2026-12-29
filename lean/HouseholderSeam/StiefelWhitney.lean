/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(2) and
Theorem 8.1(2): the second Stiefel-Whitney class and `w₂(E ⊕ E) = w₁(E) ⌣ w₁(E)`.

`OBundle.w2` is the class of a Euclidean bundle over a paracompact Hausdorff space that belongs to
the double cover `Pin(n) → O(n)` of `PinCover.lean`: the class of the defect of local lifts of the
transition functions. This is one of the usual definitions of `w₂`. The file proves the properties
that the axioms for the Stiefel-Whitney classes require of `w₂`:

* `OBundle.w2_congr`, `OBundle.w2_map`: it depends only on the isomorphism class and is natural;
* `OBundle.w2_line`, `OBundle.w2_rank_lt_two`: it is zero for line bundles and for bundles of rank
  zero;
* `OBundle.w2_sum`: the Whitney formula `w₂(E ⊕ E') = w₂(E) + w₁(E) ⌣ w₁(E') + w₂(E')`.

For the Whitney formula one takes local lifts `x_{ij}` of `g_{ij}` and `y_{ij}` of `g'_{ij}`. The
products `y_{ij} x_{ij}` in `Pin(n ⊕ n')` lift `diag(g_{ij}, g'_{ij})`, and `x_{ij} y_{jl}` is equal
to `y_{jl} x_{ij}` up to the sign `-1` to the power `a_{ij} a'_{jl}`, where
`(-1)^{a_{ij}} = det g_{ij}` (`PinSum.lean`). So the exponent of the defect of the products is the
sum of the two exponents and of `a_{ij} a'_{jl}`, which is the cup product of the classes `w₁`.

It follows that `w₂(E ⊕ E) = w₁(E)²` for every `E` (`OBundle.w2_double`), and with the results on
the space of reflectors that `w₂(λ ⊕ λ) = a²` is not zero iff `m ≥ 3` (`w2_double_axis`).
-/
import HouseholderSeam.Main
import HouseholderSeam.PinSum
import HouseholderSeam.Whitney

namespace HouseholderSeam

noncomputable section

open Matrix Set Topology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

/-! ### Local lifts of a bundle and of a direct sum -/

/-- The Euclidean bundle with given transition functions in the group `O(n)`. -/
def OBundle.ofFrames (P : GBundle X (orthogonalGroup n ℝ)) : OBundle X n where
  ι := P.ι
  U := P.U
  cover := P.cover
  g i j x := (P.g i j x).1
  cont i j := continuous_subtype_val.comp_continuousOn (P.cont i j)
  orth i j x _ _ := (P.g i j x).2
  mul i j l x hi hj hl := by rw [← Submonoid.coe_mul, P.mul i j l x hi hj hl]

lemma OBundle.ofFrames_g (P : GBundle X (orthogonalGroup n ℝ)) (i j : P.ι) (x : X) :
    (OBundle.ofFrames P).frames.g i j x = P.g i j x := Subtype.ext (toO_coe (P.g i j x).2)

/-- Every bundle on a paracompact Hausdorff space is isomorphic to one whose transition functions
have local lifts to `Pin(n)`. -/
theorem OBundle.exists_pinLift [ParacompactSpace X] [T2Space X] (T : OBundle X n) :
    ∃ S : OBundle X n, T.Iso S ∧ Nonempty ((pinCover n).Lift S.frames) := by
  obtain ⟨P, hP, ⟨m⟩⟩ := (pinCover n).exists_lift T.frames
  refine ⟨.ofFrames P, hP.trans (.of_eq id id P.cover (fun _ => subset_rfl) (fun _ => subset_rfl)
    fun i j x _ _ => (OBundle.ofFrames_g P i j x).symm), ⟨m.m, m.cont, fun i j x hi hj =>
      (m.lift i j x hi hj).trans (OBundle.ofFrames_g P i j x).symm⟩⟩

/-- Sums of isomorphic bundles are isomorphic. -/
theorem OBundle.Iso.sum {T S : OBundle X n} {T' S' : OBundle X n'} (h : T.Iso S)
    (h' : T'.Iso S') : (T.sum T').Iso (S.sum S') := by
  obtain ⟨κ, W, r, s, h, hW, hr, hs, hc, e⟩ := h
  obtain ⟨κ', W', r', s', h', hW', hr', hs', hc', e'⟩ := h'
  have ho : ∀ (A : orthogonalGroup n ℝ) (B : orthogonalGroup n' ℝ),
      fromBlocks A.1 0 0 B.1 ∈ orthogonalGroup (n ⊕ n') ℝ := fun A B => by
    have h1 := (mem_orthogonalGroup_iff n ℝ).1 A.2
    have h2 := (mem_orthogonalGroup_iff n' ℝ).1 B.2
    rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
    simp [h1, h2]
  refine ⟨κ × κ', fun p => W p.1 ∩ W' p.2, fun p => (r p.1, r' p.2), fun p => (s p.1, s' p.2),
    fun p x => ⟨_, ho (h p.1 x) (h' p.2 x)⟩, hW.inter hW', fun p x hx => ⟨hr _ hx.1, hr' _ hx.2⟩,
    fun p x hx => ⟨hs _ hx.1, hs' _ hx.2⟩, fun p => ?_, fun p q x hp hq => Subtype.ext ?_⟩
  · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have hb : Continuous fun q : orthogonalGroup n ℝ × orthogonalGroup n' ℝ =>
        fromBlocks q.1.1 0 0 q.2.1 :=
      (continuous_subtype_val.comp continuous_fst).matrix_fromBlocks continuous_const
        continuous_const (continuous_subtype_val.comp continuous_snd)
    exact hb.comp_continuousOn (((hc p.1).mono inter_subset_left).prodMk
      ((hc' p.2).mono inter_subset_right))
  · have e1 := congrArg Subtype.val (e _ _ x hp.1 hq.1)
    have e2 := congrArg Subtype.val (e' _ _ x hp.2 hq.2)
    rw [Submonoid.coe_mul, Submonoid.coe_mul, T.frames_g (hr _ hp.1) (hr _ hq.1),
      S.frames_g (hs _ hp.1) (hs _ hq.1)] at e1
    rw [Submonoid.coe_mul, Submonoid.coe_mul, T'.frames_g (hr' _ hp.2) (hr' _ hq.2),
      S'.frames_g (hs' _ hp.2) (hs' _ hq.2)] at e2
    rw [Submonoid.coe_mul, Submonoid.coe_mul,
      (T.sum T').frames_g (i := (r p.1, r' p.2)) (j := (r q.1, r' q.2))
        ⟨hr _ hp.1, hr' _ hp.2⟩ ⟨hr _ hq.1, hr' _ hq.2⟩,
      (S.sum S').frames_g (i := (s p.1, s' p.2)) (j := (s q.1, s' q.2))
        ⟨hs _ hp.1, hs' _ hp.2⟩ ⟨hs _ hq.1, hs' _ hq.2⟩]
    simp only [OBundle.sum, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add]
    rw [e1, e2]

/-- The local lifts `y_{ij} x_{ij}` of a direct sum. -/
def sumLift {T : OBundle X n} {T' : OBundle X n'} (m : (pinCover n).Lift T.frames)
    (m' : (pinCover n').Lift T'.frames) : (pinCover (n ⊕ n')).Lift (T.sum T').frames where
  m p q x := pinR n n' (m'.m p.2 q.2 x) * pinL n n' (m.m p.1 q.1 x)
  cont p q := (continuous_pinR.comp_continuousOn ((m'.cont p.2 q.2).mono
    fun x hx => ⟨hx.1.2, hx.2.2⟩)).mul (continuous_pinL.comp_continuousOn ((m.cont p.1 q.1).mono
    fun x hx => ⟨hx.1.1, hx.2.1⟩))
  lift p q x hp hq := Subtype.ext (by
    refine (pinProj_mul _ _).trans ?_
    have h1 : pinProj (m.m p.1 q.1 x) = _ := m.lift _ _ x hp.1 hq.1
    have h2 : pinProj (m'.m p.2 q.2 x) = _ := m'.lift _ _ x hp.2 hq.2
    rw [h1, h2, T.frames_g hp.1 hq.1, T'.frames_g hp.2 hq.2, (T.sum T').frames_g hp hq]
    rfl)

lemma pinBit_lift {T : OBundle X n} (m : (pinCover n).Lift T.frames) {i j : T.ι} {x : X}
    (hi : x ∈ T.U i) (hj : x ∈ T.U j) : pinBit (m.m i j x) = T.bit i j x := by
  have h : pinProj (m.m i j x) = _ := m.lift i j x hi hj
  rw [pinBit, h, T.frames_g hi hj]; rfl

/-- The exponent of the defect of the lifts of a direct sum is `k + a_{ij} a'_{jl} + k'`. -/
theorem sumLift_k {T : OBundle X n} {T' : OBundle X n'} (m : (pinCover n).Lift T.frames)
    (m' : (pinCover n').Lift T'.frames) {i j l : T.ι × T'.ι} {x : X} (hi : x ∈ (T.sum T').U i)
    (hj : x ∈ (T.sum T').U j) (hl : x ∈ (T.sum T').U l) :
    (sumLift m m').k i j l x = m.k i.1 j.1 l.1 x + T.bit i.1 j.1 x * T'.bit j.2 l.2 x +
      m'.k i.2 j.2 l.2 x := by
  let C := pinCover (n ⊕ n')
  have h1 := (sumLift m m').mul_eq hi hj hl
  have h2 := m.mul_eq hi.1 hj.1 hl.1
  have h3 := m'.mul_eq hi.2 hj.2 hl.2
  refine C.e_injective (mul_right_cancel (b := (sumLift m m').m i l x) (h1.symm.trans ?_))
  simp only [sumLift]
  have h4 := pin_comm (m.m i.1 j.1 x) (m'.m j.2 l.2 x)
  rw [pinBit_lift m hi.1 hj.1, pinBit_lift m' hj.2 hl.2] at h4
  generalize T.bit i.1 j.1 x * T'.bit j.2 l.2 x = c at *
  calc pinR n n' (m'.m i.2 j.2 x) * pinL n n' (m.m i.1 j.1 x) *
        (pinR n n' (m'.m j.2 l.2 x) * pinL n n' (m.m j.1 l.1 x))
      = pinR n n' (m'.m i.2 j.2 x) * (pinL n n' (m.m i.1 j.1 x) * pinR n n' (m'.m j.2 l.2 x)) *
          pinL n n' (m.m j.1 l.1 x) := by simp only [mul_assoc]
    _ = C.e c * (pinR n n' (m'.m i.2 j.2 x) * pinR n n' (m'.m j.2 l.2 x)) *
          (pinL n n' (m.m i.1 j.1 x) * pinL n n' (m.m j.1 l.1 x)) := by
        rw [h4, ← mul_assoc, ← C.e_comm]; simp only [mul_assoc]
    _ = C.e c * (C.e (m'.k i.2 j.2 l.2 x) * pinR n n' (m'.m i.2 l.2 x)) *
          (C.e (m.k i.1 j.1 l.1 x) * pinL n n' (m.m i.1 l.1 x)) := by
        rw [← map_mul, ← map_mul, h2, h3, map_mul, map_mul, pinCover_e_map pinL_eps,
          pinCover_e_map pinR_eps]
    _ = C.e c * C.e (m'.k i.2 j.2 l.2 x) * (pinR n n' (m'.m i.2 l.2 x) *
          C.e (m.k i.1 j.1 l.1 x)) * pinL n n' (m.m i.1 l.1 x) := by simp only [mul_assoc]
    _ = C.e (m.k i.1 j.1 l.1 x + c + m'.k i.2 j.2 l.2 x) *
          (pinR n n' (m'.m i.2 l.2 x) * pinL n n' (m.m i.1 l.1 x)) := by
        rw [← C.e_comm (m.k i.1 j.1 l.1 x), show m.k i.1 j.1 l.1 x + c + m'.k i.2 j.2 l.2 x =
          c + m'.k i.2 j.2 l.2 x + m.k i.1 j.1 l.1 x by ring, C.e_add, C.e_add]
        simp only [mul_assoc]

/-! ### The second Stiefel-Whitney class -/

variable [ParacompactSpace X] [T2Space X] [ParacompactSpace Y] [T2Space Y]

/-- The second Stiefel-Whitney class of a Euclidean bundle over a paracompact Hausdorff space,
defined as the obstruction class of the double cover `Pin(n) → O(n)`: the class in `H²(X; ℤ/2)` of
the defect `m_{ij} m_{jl} m_{il}⁻¹` of any local lifts of the transition functions to `Pin(n)`. Here
`Pin(n)` is the group in the Clifford algebra with `v² = |v|²`. -/
def OBundle.w2 (T : OBundle X n) : H2 X (ZMod 2) := (pinCover n).cls T.frames

/-- Isomorphic bundles have the same class `w₂`. -/
theorem OBundle.w2_congr {T T' : OBundle X n} (h : T.Iso T') : T.w2 = T'.w2 :=
  (pinCover n).cls_congr h

/-- Naturality: `w₂(f^*E) = f^* w₂(E)`. -/
theorem OBundle.w2_map (f : C(X, Y)) (T : OBundle Y n) : (T.map f).w2 = H2.map f T.w2 :=
  (pinCover n).cls_map f T.frames

/-- `w₂(E) = 0` iff the frame bundle of `E` is isomorphic to the image of a `Pin(n)`-bundle. -/
theorem OBundle.w2_eq_zero_iff (T : OBundle X n) : T.w2 = 0 ↔ (pinCover n).Lifts T.frames :=
  (pinCover n).cls_eq_zero_iff T.frames

/-- The **Whitney formula** in degree two: `w₂(E ⊕ E') = w₂(E) + w₁(E) ⌣ w₁(E') + w₂(E')`. -/
theorem OBundle.w2_sum (T : OBundle X n) (T' : OBundle X n') :
    (T.sum T').w2 = T.w2 + T.w1.cup T'.w1 + T'.w2 := by
  obtain ⟨S, hS, ⟨m⟩⟩ := T.exists_pinLift
  obtain ⟨S', hS', ⟨m'⟩⟩ := T'.exists_pinLift
  rw [OBundle.w1_congr hS, OBundle.w1_congr hS', OBundle.w2, OBundle.w2, OBundle.w2,
    (pinCover n).cls_eq hS m, (pinCover n').cls_eq hS' m',
    (pinCover (n ⊕ n')).cls_eq (hS.sum hS') (sumLift m m')]
  exact H2.mk_eq_iff.2 (Cocycle2.Rel.of_eq id (fun p => ((p.1, p), p.2)) (S.sum S').cover
    (fun _ => subset_rfl) (fun _ _ hx => ⟨⟨hx.1, hx⟩, hx.2⟩)
    fun i j l x hi hj hl => sumLift_k m m' hi hj hl)

/-- The class `w₂` of a line bundle is zero: `Pin(1) → O(1)` has the section that maps `-1` to the
unit vector `e`, because `e² = 1`. -/
theorem OBundle.w2_line [Unique n] (T : OBundle X n) : T.w2 = 0 := by
  have he : (Pi.single default (1 : ℝ) : n → ℝ) ⬝ᵥ Pi.single default 1 = 1 := by simp
  let c : Pin n := pinVec (Pi.single default 1)
  have hc : c * c = 1 := Subtype.ext (Units.ext (by
    change ((c : (Cl n)ˣ) : Cl n) * ((c : (Cl n)ˣ) : Cl n) = 1
    rw [pinVec_val he, cvec_mul_self, he, map_one]))
  have hadd : ∀ a b : ZMod 2, c ^ a.val * c ^ b.val = c ^ (a + b).val := fun a b => by
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl
    · rw [zero_add, ZMod.val_zero, pow_zero, one_mul]
    · rw [zero_add, ZMod.val_zero, pow_zero, one_mul]
    · rw [add_zero, ZMod.val_zero, pow_zero, mul_one]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_zero, pow_zero,
        show (1 : ZMod 2).val = 1 from rfl, pow_one, hc]
  have hdet : ∀ a : ZMod 2, (pinProj (c ^ a.val)).1.det = pm a := fun a => by
    rcases z2_cases a with rfl | rfl
    · rw [ZMod.val_zero, pow_zero, map_one, Submonoid.coe_one, det_one, pm_zero]
    · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, pinProj_pinVec he, hrefl_det he, pm_one]
  refine T.w2_eq_zero_iff.2 ⟨⟨T.ι, T.U, T.cover, fun i j x => c ^ (T.bit i j x).val,
    fun i j => cont1 (fun a : ZMod 2 => c ^ a.val) (T.isCocycle1_bit.cont i j),
    fun i j l x hi hj hl => ?_⟩, .of_eq id id T.cover (fun _ => subset_rfl) (fun _ => subset_rfl)
    fun i j x hi hj => Subtype.ext ?_⟩
  · rw [hadd, T.isCocycle1_bit.add i j l x hi hj hl]
  · refine Eq.trans ?_ (T.frames_g hi hj).symm
    have h1 : (pinProj (c ^ (T.bit i j x).val)).1.det = (T.g i j x).det :=
      (hdet _).trans (T.pm_bit hi hj)
    rw [det_unique, det_unique] at h1
    ext a b
    rw [Unique.eq_default a, Unique.eq_default b]; exact h1

/-- The class `w₂` of a bundle of rank less than two is zero. -/
theorem OBundle.w2_rank_lt_two (T : OBundle X n) (h : Fintype.card n < 2) : T.w2 = 0 := by
  rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
  · have : IsEmpty n := Fintype.card_eq_zero_iff.1 (Nat.lt_one_iff.1 h)
    exact T.w2_eq_zero_iff.2 ⟨⟨T.ι, T.U, T.cover, fun _ _ _ => 1, fun _ _ => continuousOn_const,
      fun _ _ _ _ _ _ _ => one_mul _⟩, .of_eq id id T.cover (fun _ => subset_rfl)
      (fun _ => subset_rfl) fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  · obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
    exact T.w2_line

/-- The classes `w₂` satisfy the hypotheses of `w2_double_of_whitney`. -/
def whitneyClasses (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X] :
    WhitneyClasses X where
  w2 T := T.w2
  congr h := OBundle.w2_congr h
  whitney T T' := T.w2_sum T'

/-- **Proposition 3.1(2)**: `w₂(E ⊕ E) = w₁(E) ⌣ w₁(E) = β(w₁(E))` for every Euclidean bundle `E`
over a paracompact Hausdorff space. -/
theorem OBundle.w2_double (T : OBundle X n) :
    T.double.w2 = T.w1.sq ∧ T.double.w2 = T.w1.bock :=
  w2_double_of_whitney (whitneyClasses X) T

/-- **Theorem 8.1(2)**: over the space of reflectors the axis line `λ`, in any system of unit
frames, has `w₂(λ ⊕ λ) = a²`, and this class is not zero iff `m ≥ 3`. -/
theorem w2_double_axis {m : ℕ} (F : Framing (axis m) Unit) :
    F.toOBundle.double.w2 = (aClass m).sq ∧ (F.toOBundle.double.w2 ≠ 0 ↔ 3 ≤ m) := by
  have h : F.toOBundle.double.w2 = (aClass m).sq :=
    F.toOBundle.w2_double.1.trans (congrArg H1.sq (w1_axis F))
  exact ⟨h, by rw [h]; exact sq_aClass_ne_zero_iff⟩

end

end HouseholderSeam
