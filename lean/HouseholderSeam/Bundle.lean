/-
"The Householder Seam is the Self-Cup of the Tautological Class", Sections 2, 5 and 6: Euclidean
bundles given by transition functions, their class `w₁`, and the axis line of the reflector.

`OBundle X n` is a family of continuous `O(n)`-valued transition functions on an open cover of `X`,
where `n` is a finite index set, and `OBundle.w1` is the class of `det g_{ij}`, as in Scope note
2.1. A `Framing` of a family `E` of subspaces of `ℝ^N` is the paper's embedded bundle: Stiefel
frames `Q_i` with `Q_iᵀQ_i = I` and column space `E_x`. The file proves

* that `g_{ij} = Q_iᵀQ_j` are transition functions with `Q_j = Q_i g_{ij}` (`Framing.toOBundle`,
  `Framing.eq_mul`; Scope note 2.1);
* that `w₁(E) = w₁(E')` iff the determinant lines of `E` and `E'` are isomorphic
  (`OBundle.w1_eq_iff`), and that `w₁(E)` does not depend on the frames (`Framing.w1_eq`);
* that the `-1` eigenline of the reflector is framed by the vectors `û^{(i)}`, and that its class is
  the class `a` of the pivot signs (`axisFraming`, `w1_axis`; Lemmas 5.1 and 6.1).
-/
import HouseholderSeam.CechGroups
import HouseholderSeam.Obstruction
import Mathlib.Topology.Instances.Matrix

namespace HouseholderSeam

open Matrix Set Topology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

/-- Transition functions `g_{ij} : U_i ∩ U_j → O(n)` on an open cover, with
`g_{ij} g_{jl} = g_{il}`. This is a Euclidean bundle of rank `|n|` with a choice of local frames. -/
structure OBundle (X : Type u) [TopologicalSpace X] (n : Type) [Fintype n] [DecidableEq n] where
  /-- the index set of the cover -/
  ι : Type u
  /-- the cover -/
  U : ι → Set X
  cover : IsCover U
  /-- the transition functions -/
  g : ι → ι → X → Matrix n n ℝ
  cont : ∀ i j, ContinuousOn (g i j) (U i ∩ U j)
  orth : ∀ i j x, x ∈ U i → x ∈ U j → g i j x ∈ orthogonalGroup n ℝ
  mul : ∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → g i j x * g j l x = g i l x

lemma det_orth {A : Matrix n n ℝ} (hA : A ∈ orthogonalGroup n ℝ) : A.det = 1 ∨ A.det = -1 := by
  have h := congrArg det ((mem_orthogonalGroup_iff n ℝ).1 hA)
  rw [det_mul, det_transpose, det_one] at h
  exact mul_self_eq_one_iff.1 h

section

/-- `det g_{ij} = (-1)^{a_{ij}}`: the bit `a_{ij}` of the determinant. -/
noncomputable def OBundle.bit (T : OBundle X n) (i j : T.ι) (x : X) : ZMod 2 := sb (T.g i j x).det

lemma OBundle.pm_bit (T : OBundle X n) {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    pm (T.bit i j x) = (T.g i j x).det := by
  rcases det_orth (T.orth i j x hi hj) with h | h
  · rw [bit, h, sb_of_pos one_pos, pm_zero]
  · rw [bit, h, sb_of_neg (by norm_num), pm_one]

/-- The determinants are a locally constant cocycle. -/
lemma OBundle.isCocycle1_bit (T : OBundle X n) : IsCocycle1 T.U T.bit where
  cont i j := by
    refine continuousOn_sb.comp (continuous_id.matrix_det.comp_continuousOn (T.cont i j))
      fun x hx => ?_
    rcases det_orth (T.orth i j x hx.1 hx.2) with h | h <;> simp [h]
  add i j l x hi hj hl := by
    apply pm_injective
    rw [pm_add, T.pm_bit hi hj, T.pm_bit hj hl, T.pm_bit hi hl, ← det_mul, T.mul i j l x hi hj hl]

/-- The first Stiefel-Whitney class of a bundle, defined as in Scope note 2.1 by
`w₁(E) = [det g_{ij}]`. -/
noncomputable def OBundle.w1 (T : OBundle X n) : H1 X (ZMod 2) :=
  H1.mk ⟨T.ι, T.U, T.cover, T.bit, T.isCocycle1_bit⟩

/-- Pull-back of a bundle. -/
def OBundle.map (f : C(X, Y)) (T : OBundle Y n) : OBundle X n where
  ι := T.ι
  U i := f ⁻¹' T.U i
  cover := T.cover.preimage f.continuous
  g i j x := T.g i j (f x)
  cont i j := (T.cont i j).comp f.continuous.continuousOn fun _ hx => hx
  orth i j _ hi hj := T.orth i j _ hi hj
  mul i j l _ hi hj hl := T.mul i j l _ hi hj hl

lemma OBundle.w1_map (f : C(X, Y)) (T : OBundle Y n) : (T.map f).w1 = H1.map f T.w1 := rfl

/-- The sum `E ⊕ E`, with the transition functions `diag(g, g)`. -/
def OBundle.double (T : OBundle X n) : OBundle X (n ⊕ n) where
  ι := T.ι
  U := T.U
  cover := T.cover
  g i j x := fromBlocks (T.g i j x) 0 0 (T.g i j x)
  cont i j := by
    have h := T.cont i j
    refine continuousOn_pi.2 fun p => continuousOn_pi.2 fun q => ?_
    have he : ∀ a b, ContinuousOn (fun x => T.g i j x a b) (T.U i ∩ T.U j) := fun a b =>
      (continuousOn_pi.1 (continuousOn_pi.1 h a)) b
    rcases p with p | p <;> rcases q with q | q <;>
      first | exact he p q | exact continuousOn_const
  orth i j x hi hj := by
    have h := (mem_orthogonalGroup_iff n ℝ).1 (T.orth i j x hi hj)
    rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
    simp [h]
  mul i j l x hi hj hl := by
    rw [fromBlocks_multiply]; simp [T.mul i j l x hi hj hl]

/-- The caution after Lemma 6.1: `w₁(E ⊕ E) = 0` for every `E`, although `E ⊕ E` contains `E`. -/
theorem OBundle.w1_double (T : OBundle X n) : T.double.w1 = 0 := by
  refine H1.mk_eq_zero_iff.2 ⟨T.ι, T.U, id, T.cover, fun _ => subset_rfl, ?_⟩
  refine (isCob1_zero T.U).congr fun i j x hi hj => pm_injective ?_
  change _ = pm (T.double.bit i j x)
  rw [pm_bit T.double (i := i) (j := j) hi hj, pm_zero]
  change (1 : ℝ) = (fromBlocks (T.g i j x) 0 0 (T.g i j x)).det
  rw [det_fromBlocks_zero₂₁]
  rcases det_orth (T.orth i j x hi hj) with h | h <;> rw [h] <;> norm_num

/-- An isomorphism of the determinant lines of two bundles: on a common refinement of the covers it
is multiplication by a continuous function `h_i` without zeros in the two frames over `W_i`, and
these functions are compatible with the transition functions. -/
def OBundle.DetIso (T : OBundle X n) (T' : OBundle X n') : Prop :=
  ∃ (κ : Type u) (W : κ → Set X) (r : κ → T.ι) (s : κ → T'.ι) (h : κ → X → ℝ), IsCover W ∧
    (∀ k, W k ⊆ T.U (r k)) ∧ (∀ k, W k ⊆ T'.U (s k)) ∧
    (∀ k, ContinuousOn (h k) (W k)) ∧ (∀ k x, x ∈ W k → h k x ≠ 0) ∧
    ∀ i j x, x ∈ W i → x ∈ W j →
      h i x * (T.g (r i) (r j) x).det = (T'.g (s i) (s j) x).det * h j x

/-- `w₁(E) = w₁(E')` iff `det E ≅ det E'`. -/
theorem OBundle.w1_eq_iff (T : OBundle X n) (T' : OBundle X n') : T.w1 = T'.w1 ↔ DetIso T T' := by
  refine H1.mk_eq_iff.trans ⟨?_, ?_⟩
  · rintro ⟨κ, W, r, s, hW, hr, hs, b, hb, h⟩
    refine ⟨κ, W, r, s, fun k x => pm (b k x), hW, hr, hs, fun k => cont1 pm (hb k),
      fun k x _ => pm_ne_zero _, fun i j x hi hj => ?_⟩
    have e : b j x - b i x = T.bit (r i) (r j) x - T'.bit (s i) (s j) x := h i j x hi hj
    rw [← T.pm_bit (hr i hi) (hr j hj), ← T'.pm_bit (hs i hi) (hs j hj), ← pm_add, ← pm_add]
    congr 1
    revert e
    generalize b i x = p; generalize b j x = q
    generalize T.bit (r i) (r j) x = s; generalize T'.bit _ _ x = t
    revert p q s t; decide
  · rintro ⟨κ, W, r, s, h, hW, hr, hs, hc, h0, hh⟩
    refine ⟨κ, W, r, s, hW, hr, hs, fun k x => sb (h k x),
      fun k => continuousOn_sb.comp (hc k) fun x hx => h0 k x hx, fun i j x hi hj => ?_⟩
    have e := congrArg sb (hh i j x hi hj)
    have d1 : (T.g (r i) (r j) x).det ≠ 0 := by
      rw [← T.pm_bit (hr i hi) (hr j hj)]; exact pm_ne_zero _
    have d2 : (T'.g (s i) (s j) x).det ≠ 0 := by
      rw [← T'.pm_bit (hs i hi) (hs j hj)]; exact pm_ne_zero _
    rw [sb_mul (h0 i x hi) d1, sb_mul d2 (h0 j x hj)] at e
    change sb (h j x) - sb (h i x) = sb (T.g (r i) (r j) x).det - sb (T'.g (s i) (s j) x).det
    revert e
    generalize sb (h i x) = p; generalize sb (h j x) = q
    generalize sb (T.g (r i) (r j) x).det = s; generalize sb (T'.g _ _ x).det = t
    revert p q s t; decide

end

/-! ### Embedded bundles -/

variable {N : ℕ} {E : X → Submodule ℝ (Fin N → ℝ)}

/-- **Scope note 2.1.** Stiefel frames of a family `E` of subspaces of `ℝ^N` over an open cover:
`Q_i` is continuous on `U_i`, `Q_iᵀ Q_i = I`, and the columns of `Q_i(x)` span `E_x`. -/
structure Framing (E : X → Submodule ℝ (Fin N → ℝ)) (n : Type) [Fintype n] [DecidableEq n] where
  /-- the index set of the cover -/
  ι : Type u
  /-- the cover -/
  U : ι → Set X
  cover : IsCover U
  /-- the frames -/
  Q : ι → X → Matrix (Fin N) n ℝ
  cont : ∀ i, ContinuousOn (Q i) (U i)
  orth : ∀ i x, x ∈ U i → (Q i x)ᵀ * Q i x = 1
  range : ∀ i x, x ∈ U i → LinearMap.range (Q i x).mulVecLin = E x

omit [DecidableEq n'] in
/-- If `P` and `Q` have orthonormal columns and the same column space, then `PPᵀQ = Q`. -/
lemma proj_mul {P : Matrix (Fin N) n ℝ} {Q : Matrix (Fin N) n' ℝ} (hP : Pᵀ * P = 1)
    (h : LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) : P * (Pᵀ * Q) = Q := by
  classical
  have key : ∀ v, P *ᵥ (Pᵀ *ᵥ (Q *ᵥ v)) = Q *ᵥ v := by
    intro v
    obtain ⟨w, hw⟩ := h ⟨v, rfl⟩
    simp only [mulVecLin_apply] at hw
    rw [← hw, mulVec_mulVec w, hP, one_mulVec]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one, mulVec_single_one, Matrix.mul_assoc] at this
  exact this

section

/-- `Q_j = Q_i g_{ij}` for `g_{ij} = Q_iᵀ Q_j`. -/
theorem Framing.eq_mul (F : Framing E n) {i j : F.ι} {x : X} (hi : x ∈ F.U i) (hj : x ∈ F.U j) :
    F.Q j x = F.Q i x * ((F.Q i x)ᵀ * F.Q j x) :=
  (proj_mul (F.orth i x hi) (by rw [F.range i x hi, F.range j x hj])).symm

/-- **Scope note 2.1**: `g_{ij} = Q_iᵀ Q_j` is a cocycle with values in the orthogonal group. -/
def Framing.toOBundle (F : Framing E n) : OBundle X n where
  ι := F.ι
  U := F.U
  cover := F.cover
  g i j x := (F.Q i x)ᵀ * F.Q j x
  cont i j := by
    have h1 : ContinuousOn (fun x => (F.Q i x)ᵀ) (F.U i ∩ F.U j) :=
      (continuous_id.matrix_transpose).comp_continuousOn ((F.cont i).mono inter_subset_left)
    have h2 := (F.cont j).mono (inter_subset_right (s := F.U i))
    exact (Continuous.matrix_mul continuous_fst continuous_snd).comp_continuousOn (h1.prodMk h2)
  orth i j x hi hj := by
    rw [mem_orthogonalGroup_iff', transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← F.eq_mul hi hj, F.orth j x hj]
  mul i j l x hi hj hl := by rw [Matrix.mul_assoc, ← F.eq_mul hj hl]

/-- The class `w₁(E) = [det Q_iᵀQ_j]`. -/
noncomputable def Framing.w1 (F : Framing E n) : H1 X (ZMod 2) := F.toOBundle.w1

/-- `w₁(E)` does not depend on the frames and on the cover. -/
theorem Framing.w1_eq (F F' : Framing E n) : F.w1 = F'.w1 := by
  refine (OBundle.w1_eq_iff _ _).2 ⟨F.ι × F'.ι, fun p => F.U p.1 ∩ F'.U p.2, Prod.fst, Prod.snd,
    fun p x => ((F'.Q p.2 x)ᵀ * F.Q p.1 x).det, F.cover.inter F'.cover, fun p x hx => hx.1,
    fun p x hx => hx.2, fun p => ?_, fun p x hx => ?_, fun p q x hp hq => ?_⟩
  · have h1 : ContinuousOn (fun x => (F'.Q p.2 x)ᵀ) (F.U p.1 ∩ F'.U p.2) :=
      (continuous_id.matrix_transpose).comp_continuousOn ((F'.cont p.2).mono inter_subset_right)
    have h2 := (F.cont p.1).mono (inter_subset_left (t := F'.U p.2))
    exact (Continuous.matrix_mul continuous_fst continuous_snd).matrix_det.comp_continuousOn
      (h1.prodMk h2)
  · have h : ((F'.Q p.2 x)ᵀ * F.Q p.1 x)ᵀ * ((F'.Q p.2 x)ᵀ * F.Q p.1 x) = 1 := by
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, proj_mul (F'.orth p.2 x hx.2)
        (by rw [F.range _ x hx.1, F'.range _ x hx.2]), F.orth _ x hx.1]
    intro h0
    have h1 := congrArg det h
    rw [det_mul, show ((F'.Q p.2 x)ᵀ * F.Q p.1 x).det = 0 from h0, mul_zero, det_one] at h1
    exact zero_ne_one h1
  · change ((F'.Q p.2 x)ᵀ * F.Q p.1 x).det * ((F.Q p.1 x)ᵀ * F.Q q.1 x).det =
      ((F'.Q p.2 x)ᵀ * F'.Q q.2 x).det * ((F'.Q q.2 x)ᵀ * F.Q q.1 x).det
    rw [← det_mul, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← F.eq_mul hp.1 hq.1,
      proj_mul (F'.orth q.2 x hq.2) (by rw [F.range _ x hq.1, F'.range _ x hq.2])]

end

/-! ### The axis line of the reflector -/

variable {m : ℕ}

/-- The class `a ∈ H¹(Refl m; ℤ/2)` of the pivot-sign cocycle `ε_{ij} = sign(u_i u_j)` on the charts
`V_i`. For `m ≥ 2` it is the only nonzero class (Theorem 8.1(1), `eq_zero_or_eq_aClass`). -/
noncomputable def aClass (m : ℕ) : H1 (Refl m) (ZMod 2) :=
  H1.mk ⟨Fin m, chart, isCover_chart m, pivot, isCocycle1_pivot m⟩

/-- The `-1` eigenline map `ℓ(H) = ker(H + I)` of Lemma 5.1, as a family of lines in `ℝ^m`. -/
def axis (m : ℕ) (H : Refl m) : Submodule ℝ (Fin m → ℝ) := LinearMap.ker (H.1 + 1).mulVecLin

/-- **Lemma 5.1**: `ℓ(H(u)) = ℝu`, the line spanned by `u`. -/
theorem axis_mk {u : Fin m → ℝ} (hu : u ≠ 0) :
    axis m (Refl.mk u hu) = Submodule.span ℝ {u} := ker_hou_add_one hu

/-- **Lemma 6.1**: the vectors `û^{(i)}` are Stiefel frames of the axis line over the charts
`V_i`. -/
noncomputable def axisFraming (m : ℕ) : Framing (axis m) Unit where
  ι := Fin m
  U := chart
  cover := isCover_chart m
  Q i H := replicateCol Unit (sec i H)
  cont i := continuousOn_pi.2 fun j => continuousOn_pi.2 fun _ =>
    continuousOn_pi.1 (continuousOn_sec i) j
  orth i H hH := by
    ext p q
    simpa [mul_apply, dotProduct] using (sec_spec hH).1
  range i H hH := by
    have hs := sec_spec hH
    have hne : sec i H ≠ 0 := fun h => by
      have := hs.1; rw [h, zero_dotProduct] at this; exact zero_ne_one this
    rw [axis, hs.2.2, ker_hou_add_one hne]
    ext v
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t (), by ext k; simp [mulVec, dotProduct, mul_comm]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨fun _ => c, by ext k; simp [mulVec, dotProduct, mul_comm]⟩

/-- The transition function of the axis line in these frames is `ε_{ij} = sign(u_i u_j)`. -/
theorem axisFraming_g {i j : Fin m} {H : Refl m} (hi : H ∈ chart i) (hj : H ∈ chart j) :
    (axisFraming m).toOBundle.g i j H = of fun _ _ => pm (pivot i j H) := by
  ext p q
  change ((replicateCol Unit (sec i H))ᵀ * replicateCol Unit (sec j H)) p q = _
  rw [sec_transition hi hj]
  have h := (sec_spec hi).1
  rw [dotProduct] at h
  simp only [mul_apply, transpose_apply, replicateCol_apply, Pi.smul_apply, smul_eq_mul, of_apply]
  conv_rhs => rw [← mul_one (pm _), ← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Lemma 5.1**, `w₁(q^*ℓ) = a`, and **Lemma 6.1**, `[ε] = w₁(λ) = a`: the class of the axis line,
computed in any frames, is the class of the pivot signs. -/
theorem w1_axis (F : Framing (axis m) Unit) : F.w1 = aClass m := by
  rw [F.w1_eq (axisFraming m)]
  refine H1.mk_eq_iff.2 (Cocycle1.Rel.of_eq id id (isCover_chart m) (fun _ => subset_rfl)
    (fun _ => subset_rfl) fun i j H hi hj => pm_injective ?_)
  change pm ((axisFraming m).toOBundle.bit i j H) = _
  rw [OBundle.pm_bit _ hi hj, axisFraming_g hi hj]
  simp

/-- The last clause of **Lemma 6.1**: if the determinant line of a bundle `E` over `Refl m` is
isomorphic to the axis line, then `w₁(E) = a`, and conversely. -/
theorem w1_eq_aClass_iff (T : OBundle (Refl m) n) :
    T.w1 = aClass m ↔ OBundle.DetIso T (axisFraming m).toOBundle := by
  rw [← w1_axis (axisFraming m)]; exact OBundle.w1_eq_iff _ _

end HouseholderSeam
