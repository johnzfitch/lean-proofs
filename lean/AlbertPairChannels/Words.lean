/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.3 and Appendix D: the ten polynomial invariants of a pair (the pair words), the
twenty-one of a triple, their gradients with respect to the trace form, and the Jacobians.

The words of a triple `(p, q, r)` are ordered by first introduction: three of `r`, seven that
contain `q` and possibly `r`, eleven that contain `p`. The Jacobian is block triangular in this
order, so it has independent rows if the three diagonal blocks have.
-/
import AlbertPairChannels.IntModel
import AlbertPairChannels.Diagonal
import AlbertPairChannels.Generic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

/-! ### The words and their gradients -/

/-- The three invariants `tr x`, `σ₂(x)`, `N(x)` of one element. -/
noncomputable def w3 (x : J) : Fin 3 → ℝ := ![tr x, sig x, nrm x]

/-- The seven words of `x` and of the pair `(x, y)`: the unary ones of `x` and `⟨x, y⟩`,
`d_N(x, x, y)`, `d_N(x, y, y)`, `⟨x#, y#⟩`. -/
noncomputable def w7 (x y : J) : Fin 7 → ℝ :=
  ![tr x, sig x, nrm x, ⟪x, y⟫, dN x x y, dN x y y, ⟪sharp x, sharp y⟫]

/-- The eleven words of `x`, of `(x, y)` and of `(x, z)`. -/
noncomputable def w11 (x y z : J) : Fin 11 → ℝ :=
  ![tr x, sig x, nrm x, ⟪x, y⟫, dN x x y, dN x y y, ⟪sharp x, sharp y⟫,
    ⟪x, z⟫, dN x x z, dN x z z, ⟪sharp x, sharp z⟫]

/-- The gradients of `w3`. -/
noncomputable def g3 (x : J) : Fin 3 → J := ![1, tr x • (1 : J) - x, sharp x]

/-- The gradients of `w7` with respect to `x`. -/
noncomputable def g7 (x y : J) : Fin 7 → J :=
  ![1, tr x • (1 : J) - x, sharp x, y, (1 / 3 : ℝ) • cross x y, (1 / 3 : ℝ) • sharp y,
    cross x (sharp y)]

/-- The gradients of `w7` with respect to `y`. -/
noncomputable def h7 (x y : J) : Fin 7 → J :=
  ![0, 0, 0, x, (1 / 3 : ℝ) • sharp x, (1 / 3 : ℝ) • cross x y, cross y (sharp x)]

/-- The gradients of `w11` with respect to `x`. -/
noncomputable def g11 (x y z : J) : Fin 11 → J :=
  ![1, tr x • (1 : J) - x, sharp x, y, (1 / 3 : ℝ) • cross x y, (1 / 3 : ℝ) • sharp y,
    cross x (sharp y), z, (1 / 3 : ℝ) • cross x z, (1 / 3 : ℝ) • sharp z, cross x (sharp z)]

/-- The gradients of `w11` with respect to `y`. -/
noncomputable def h11 (x y : J) : Fin 11 → J :=
  ![0, 0, 0, x, (1 / 3 : ℝ) • sharp x, (1 / 3 : ℝ) • cross x y, cross y (sharp x), 0, 0, 0, 0]

/-- The gradients of `w11` with respect to `z`. -/
noncomputable def k11 (x z : J) : Fin 11 → J :=
  ![0, 0, 0, 0, 0, 0, 0, x, (1 / 3 : ℝ) • sharp x, (1 / 3 : ℝ) • cross x z, cross z (sharp x)]

/-! ### Derivatives -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → J} {f' g' : E →L[ℝ] J}
  {x : E}

/-- The bilinear map `x × y` with its continuity. -/
noncomputable def crossC : J →L[ℝ] J →L[ℝ] J := crossL.toContinuousBilinearMap

@[simp] lemma crossC_apply (x y : J) : crossC x y = cross x y := rfl

lemma hd_congr {φ : E → ℝ} {A B : E →L[ℝ] ℝ} (h : HasFDerivAt φ A x) (e : ∀ v, A v = B v) :
    HasFDerivAt φ B x := by rwa [← ContinuousLinearMap.ext e]

lemma hd_sharp (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => sharp (f y)) ((crossC (f x)).comp f') x := by
  have h1 : HasFDerivAt (fun y => (1 / 2 : ℝ) • crossC (f y) (f y))
      ((1 / 2 : ℝ) • (((crossC (f x)).comp f') + (crossC.flip (f x)).comp f')) x := by
    have h2 := (crossC.hasFDerivAt.comp x hf).clm_apply hf
    refine (h2.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v : 1
    simp
  have e : (fun y => (1 / 2 : ℝ) • crossC (f y) (f y)) = fun y => sharp (f y) := by
    funext y; rw [crossC_apply, cross_self]; module
  rw [e] at h1
  refine h1.congr_fderiv ?_
  ext v : 1
  change (1 / 2 : ℝ) • (cross (f x) (f' v) + cross (f' v) (f x)) = cross (f x) (f' v)
  rw [cross_comm (f' v)]; module

lemma hd_tr (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => tr (f y)) ((innerSL ℝ (1 : J)).comp f') x := by
  have h := (innerSL ℝ (1 : J)).hasFDerivAt.comp x hf
  have e : (innerSL ℝ (1 : J) ∘ f) = fun y => tr (f y) := funext fun y => inner_one_left (f y)
  rwa [e] at h

lemma hd_inner (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => ⟪f y, g y⟫) ((innerSL ℝ (g x)).comp f' + (innerSL ℝ (f x)).comp g')
      x := by
  refine hd_congr (hf.inner ℝ hg) fun v => ?_
  change ⟪f x, g' v⟫ + ⟪f' v, g x⟫ = ⟪g x, f' v⟫ + ⟪f x, g' v⟫
  rw [real_inner_comm (f' v), add_comm]

lemma hd_sig (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => sig (f y)) ((innerSL ℝ (tr (f x) • (1 : J) - f x)).comp f') x := by
  have h := (hd_sharp hf)
  have h1 := hd_tr h
  simp only [tr_sharp] at h1
  refine hd_congr h1 fun v => ?_
  change ⟪(1 : J), cross (f x) (f' v)⟫ = ⟪tr (f x) • (1 : J) - f x, f' v⟫
  rw [inner_one_left, tr_cross, inner_sub_left, inner_smul_left, inner_one_left]; simp

lemma hd_nrm (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => nrm (f y)) ((innerSL ℝ (sharp (f x))).comp f') x := by
  have h := (hd_inner (hd_sharp hf) hf).const_mul (1 / 3 : ℝ)
  have e : (fun y => (1 / 3 : ℝ) * ⟪sharp (f y), f y⟫) = fun y => nrm (f y) := by
    funext y; rw [inner_sharp_self]; ring
  rw [e] at h
  refine hd_congr h fun v => ?_
  change (1 / 3 : ℝ) * (⟪f x, cross (f x) (f' v)⟫ + ⟪sharp (f x), f' v⟫) = ⟪sharp (f x), f' v⟫
  rw [inner_cross_self]; ring

lemma dN_left (x y : J) : dN x x y = (1 / 3 : ℝ) * ⟪sharp x, y⟫ := by
  rw [dN, cross_self, inner_smul_left]; simp; ring

lemma dN_right (x y : J) : dN x y y = (1 / 3 : ℝ) * ⟪sharp y, x⟫ := by
  rw [dN_rotate, dN_left]

lemma hd_dN_left (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => dN (f y) (f y) (g y))
      ((innerSL ℝ ((1 / 3 : ℝ) • cross (f x) (g x))).comp f' +
        (innerSL ℝ ((1 / 3 : ℝ) • sharp (f x))).comp g') x := by
  simp only [dN_left]
  refine hd_congr ((hd_inner (hd_sharp hf) hg).const_mul (1 / 3 : ℝ)) fun v => ?_
  change (1 / 3 : ℝ) * (⟪g x, cross (f x) (f' v)⟫ + ⟪sharp (f x), g' v⟫) =
    ⟪(1 / 3 : ℝ) • cross (f x) (g x), f' v⟫ + ⟪(1 / 3 : ℝ) • sharp (f x), g' v⟫
  rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, ← inner_cross_right,
    cross_comm (g x)]
  ring

lemma hd_dN_right (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => dN (f y) (g y) (g y))
      ((innerSL ℝ ((1 / 3 : ℝ) • sharp (g x))).comp f' +
        (innerSL ℝ ((1 / 3 : ℝ) • cross (f x) (g x))).comp g') x := by
  simp only [dN_right]
  refine hd_congr ((hd_inner (hd_sharp hg) hf).const_mul (1 / 3 : ℝ)) fun v => ?_
  change (1 / 3 : ℝ) * (⟪f x, cross (g x) (g' v)⟫ + ⟪sharp (g x), f' v⟫) =
    ⟪(1 / 3 : ℝ) • sharp (g x), f' v⟫ + ⟪(1 / 3 : ℝ) • cross (f x) (g x), g' v⟫
  rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, ← inner_cross_right]
  ring

lemma hd_sharps (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => ⟪sharp (f y), sharp (g y)⟫)
      ((innerSL ℝ (cross (f x) (sharp (g x)))).comp f' +
        (innerSL ℝ (cross (g x) (sharp (f x)))).comp g') x := by
  refine hd_congr (hd_inner (hd_sharp hf) (hd_sharp hg)) fun v => ?_
  change ⟪sharp (g x), cross (f x) (f' v)⟫ + ⟪sharp (f x), cross (g x) (g' v)⟫ =
    ⟪cross (f x) (sharp (g x)), f' v⟫ + ⟪cross (g x) (sharp (f x)), g' v⟫
  rw [← inner_cross_right, ← inner_cross_right, cross_comm (sharp (g x)),
    cross_comm (sharp (f x))]

lemma hd_w3 (hf : HasFDerivAt f f' x) (i : Fin 3) :
    HasFDerivAt (fun y => w3 (f y) i) ((innerSL ℝ (g3 (f x) i)).comp f') x := by
  fin_cases i
  exacts [hd_tr hf, hd_sig hf, hd_nrm hf]

lemma hd_add_zero {φ : E → ℝ} {A : E →L[ℝ] ℝ} (h : HasFDerivAt φ A x) :
    HasFDerivAt φ (A + (innerSL ℝ (0 : J)).comp g') x := hd_congr h fun v => by
  change A v = A v + ⟪(0 : J), g' v⟫
  rw [inner_zero_left, add_zero]

lemma hd_zero_add {φ : E → ℝ} {A B : E →L[ℝ] ℝ} (h : HasFDerivAt φ (A + B) x) :
    HasFDerivAt φ (A + (innerSL ℝ (0 : J)).comp g' + B) x := hd_congr h fun v => by
  change A v + B v = A v + ⟪(0 : J), g' v⟫ + B v
  rw [inner_zero_left, add_zero]

lemma hd_w7 (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (i : Fin 7) :
    HasFDerivAt (fun y => w7 (f y) (g y) i)
      ((innerSL ℝ (g7 (f x) (g x) i)).comp f' + (innerSL ℝ (h7 (f x) (g x) i)).comp g') x := by
  fin_cases i
  exacts [hd_add_zero (hd_tr hf), hd_add_zero (hd_sig hf), hd_add_zero (hd_nrm hf),
    hd_inner hf hg, hd_dN_left hf hg, hd_dN_right hf hg, hd_sharps hf hg]

lemma hd_w11 {h : E → J} {h' : E →L[ℝ] J} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hh : HasFDerivAt h h' x) (i : Fin 11) : HasFDerivAt (fun y => w11 (f y) (g y) (h y) i)
      ((innerSL ℝ (g11 (f x) (g x) (h x) i)).comp f' + (innerSL ℝ (h11 (f x) (g x) i)).comp g' +
        (innerSL ℝ (k11 (f x) (h x) i)).comp h') x := by
  fin_cases i
  exacts [hd_add_zero (hd_add_zero (hd_tr hf)), hd_add_zero (hd_add_zero (hd_sig hf)),
    hd_add_zero (hd_add_zero (hd_nrm hf)), hd_add_zero (hd_inner hf hg),
    hd_add_zero (hd_dN_left hf hg), hd_add_zero (hd_dN_right hf hg), hd_add_zero (hd_sharps hf hg),
    hd_zero_add (hd_inner hf hh), hd_zero_add (hd_dN_left hf hh), hd_zero_add (hd_dN_right hf hh),
    hd_zero_add (hd_sharps hf hh)]

end

/-! ### The words of pairs and triples -/

/-- The ten pair words of `(p, q)`: `tr q, σ₂(q), N(q)`, then `tr p, σ₂(p), N(p), ⟨p, q⟩,
d_N(p, p, q), d_N(p, q, q), ⟨p#, q#⟩`. -/
noncomputable def pairWords (x : J × J) : Fin 3 ⊕ Fin 7 → ℝ := Sum.elim (w3 x.2) (w7 x.1 x.2)

/-- The twenty-one words of a triple `(p, q, r)`: three of each element and four of each pair. -/
noncomputable def tripleWords (x : J × J × J) : Fin 3 ⊕ Fin 7 ⊕ Fin 11 → ℝ :=
  Sum.elim (w3 x.2.2) (Sum.elim (w7 x.2.1 x.2.2) (w11 x.1 x.2.1 x.2.2))

/-- The differential of a pair word. -/
noncomputable def dPair (x : J × J) (i : Fin 3 ⊕ Fin 7) : J × J →L[ℝ] ℝ :=
  fderiv ℝ (fun y => pairWords y i) x

/-- The differential of a triple word. -/
noncomputable def dTriple (x : J × J × J) (i : Fin 3 ⊕ Fin 7 ⊕ Fin 11) : J × J × J →L[ℝ] ℝ :=
  fderiv ℝ (fun y => tripleWords y i) x

lemma dPair_inl (x v : J × J) (i : Fin 3) : dPair x (.inl i) v = ⟪g3 x.2 i, v.2⟫ :=
  congrArg (fun A : J × J →L[ℝ] ℝ => A v) (hd_w3 (hasFDerivAt_snd (p := x)) i).fderiv

lemma dPair_inr (x v : J × J) (i : Fin 7) :
    dPair x (.inr i) v = ⟪g7 x.1 x.2 i, v.1⟫ + ⟪h7 x.1 x.2 i, v.2⟫ := by
  have h := (hd_w7 (f := fun y : J × J => y.1) (g := fun y : J × J => y.2) (x := x)
    hasFDerivAt_fst hasFDerivAt_snd i).fderiv
  have e : dPair x (.inr i) = fderiv ℝ (fun y : J × J => w7 y.1 y.2 i) x := rfl
  rw [e, h]; rfl

lemma pairWords_differentiable (i : Fin 3 ⊕ Fin 7) : Differentiable ℝ fun y => pairWords y i := by
  intro x
  rcases i with i | i
  exacts [(hd_w3 hasFDerivAt_snd i).differentiableAt,
    (hd_w7 hasFDerivAt_fst hasFDerivAt_snd i).differentiableAt]

lemma hd_mid (x : J × J × J) : HasFDerivAt (fun y : J × J × J => y.2.1)
    ((ContinuousLinearMap.fst ℝ J J).comp (ContinuousLinearMap.snd ℝ J (J × J))) x :=
  hasFDerivAt_fst.comp x hasFDerivAt_snd

lemma hd_last (x : J × J × J) : HasFDerivAt (fun y : J × J × J => y.2.2)
    ((ContinuousLinearMap.snd ℝ J J).comp (ContinuousLinearMap.snd ℝ J (J × J))) x :=
  hasFDerivAt_snd.comp x hasFDerivAt_snd

lemma dTriple_inl (x v : J × J × J) (i : Fin 3) : dTriple x (.inl i) v = ⟪g3 x.2.2 i, v.2.2⟫ :=
  congrArg (fun A : J × J × J →L[ℝ] ℝ => A v) (hd_w3 (hd_last x) i).fderiv

lemma dTriple_inm (x v : J × J × J) (i : Fin 7) : dTriple x (.inr (.inl i)) v =
    ⟪g7 x.2.1 x.2.2 i, v.2.1⟫ + ⟪h7 x.2.1 x.2.2 i, v.2.2⟫ :=
  congrArg (fun A : J × J × J →L[ℝ] ℝ => A v) (hd_w7 (hd_mid x) (hd_last x) i).fderiv

lemma dTriple_inr (x v : J × J × J) (i : Fin 11) : dTriple x (.inr (.inr i)) v =
    ⟪g11 x.1 x.2.1 x.2.2 i, v.1⟫ + ⟪h11 x.1 x.2.1 i, v.2.1⟫ + ⟪k11 x.1 x.2.2 i, v.2.2⟫ := by
  have h := (hd_w11 (f := fun y : J × J × J => y.1) (g := fun y : J × J × J => y.2.1)
    (h := fun y : J × J × J => y.2.2) (x := x) hasFDerivAt_fst (hd_mid x) (hd_last x) i).fderiv
  have e : dTriple x (.inr (.inr i)) =
    fderiv ℝ (fun y : J × J × J => w11 y.1 y.2.1 y.2.2 i) x := rfl
  rw [e, h]; rfl

lemma tripleWords_differentiable (i : Fin 3 ⊕ Fin 7 ⊕ Fin 11) :
    Differentiable ℝ fun y => tripleWords y i := by
  intro x
  rcases i with i | i | i
  exacts [(hd_w3 (hd_last x) i).differentiableAt,
    (hd_w7 (hd_mid x) (hd_last x) i).differentiableAt,
    (hd_w11 hasFDerivAt_fst (hd_mid x) (hd_last x) i).differentiableAt]

/-! ### Independence from the diagonal blocks -/

lemma coeff_zero {ι : Type*} [Fintype ι] {g : ι → J} (hg : LinearIndependent ℝ g) {c : ι → ℝ}
    (h : ∀ v, ∑ i, c i * ⟪g i, v⟫ = 0) : ∀ i, c i = 0 := by
  refine Fintype.linearIndependent_iff.1 hg c (ext_inner_right ℝ fun v => ?_)
  rw [sum_inner, inner_zero_left, ← h v]
  exact sum_congr rfl fun i _ => by rw [inner_smul_left]; rfl

/-- The pair words have independent differentials if the two diagonal blocks have. -/
theorem dPair_independent {x : J × J} (h1 : LinearIndependent ℝ (g3 x.2))
    (h2 : LinearIndependent ℝ (g7 x.1 x.2)) : LinearIndependent ℝ (dPair x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h : ∀ v : J × J, ∑ i, c (.inl i) * ⟪g3 x.2 i, v.2⟫ +
      ∑ i, c (.inr i) * (⟪g7 x.1 x.2 i, v.1⟫ + ⟪h7 x.1 x.2 i, v.2⟫) = 0 := fun v => by
    have h := congrArg (fun A : J × J →L[ℝ] ℝ => A v) hc
    simp only [Fintype.sum_sum_type, add_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dPair_inl, dPair_inr] at h
    exact h
  have h3 : ∀ i, c (.inr i) = 0 := coeff_zero h2 fun v => by
    have := h (v, 0)
    simpa only [inner_zero_right, mul_zero, sum_const_zero, zero_add, add_zero] using this
  have h4 : ∀ i, c (.inl i) = 0 := coeff_zero h1 fun v => by
    have := h (0, v)
    simpa only [h3, zero_mul, sum_const_zero, add_zero] using this
  rintro (i | i)
  exacts [h4 i, h3 i]

/-- The triple words have independent differentials if the three diagonal blocks have. -/
theorem dTriple_independent {x : J × J × J} (h1 : LinearIndependent ℝ (g3 x.2.2))
    (h2 : LinearIndependent ℝ (g7 x.2.1 x.2.2)) (h3 : LinearIndependent ℝ (g11 x.1 x.2.1 x.2.2)) :
    LinearIndependent ℝ (dTriple x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h : ∀ v : J × J × J, ∑ i, c (.inl i) * ⟪g3 x.2.2 i, v.2.2⟫ +
      (∑ i, c (.inr (.inl i)) * (⟪g7 x.2.1 x.2.2 i, v.2.1⟫ + ⟪h7 x.2.1 x.2.2 i, v.2.2⟫) +
      ∑ i, c (.inr (.inr i)) * (⟪g11 x.1 x.2.1 x.2.2 i, v.1⟫ + ⟪h11 x.1 x.2.1 i, v.2.1⟫ +
        ⟪k11 x.1 x.2.2 i, v.2.2⟫)) = 0 := fun v => by
    have h := congrArg (fun A : J × J × J →L[ℝ] ℝ => A v) hc
    simp only [Fintype.sum_sum_type, add_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dTriple_inl, dTriple_inm,
      dTriple_inr] at h
    exact h
  have h4 : ∀ i, c (.inr (.inr i)) = 0 := coeff_zero h3 fun v => by
    have := h (v, 0, 0)
    simpa only [inner_zero_right, mul_zero, sum_const_zero, zero_add, add_zero] using this
  have h5 : ∀ i, c (.inr (.inl i)) = 0 := coeff_zero h2 fun v => by
    have := h (0, v, 0)
    simpa only [h4, zero_mul, inner_zero_right, mul_zero, sum_const_zero, zero_add,
      add_zero] using this
  have h6 : ∀ i, c (.inl i) = 0 := coeff_zero h1 fun v => by
    have := h (0, 0, v)
    simpa only [h4, h5, zero_mul, sum_const_zero, add_zero] using this
  rintro (i | i | i)
  exacts [h6 i, h5 i, h4 i]

end AlbertPairChannels
