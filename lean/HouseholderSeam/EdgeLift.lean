/-
"The Householder Seam is the Self-Cup of the Tautological Class", Proposition 3.1(1) and Theorem
9.1(1): the triple defect of a choice of fourth roots of unity.

For a bundle with transition functions `g_{ij}` an `EdgeLift` is a choice of locally constant
`ζ_{ij} ∈ μ₄` with `ζ_{ij}² = det g_{ij}` and `ζ_{ji} = ζ_{ij}⁻¹`, and `EdgeLift.kappa` is
`κ_{ijl} = ζ_{ij} ζ_{jl} ζ_{li}`. The file proves that `κ` is a cocycle with values in `{1, -1}`
(`EdgeLift.kappa_eq`, `EdgeLift.kappa_cocycle`), that its class is `β(w₁(E)) = w₁(E) ⌣ w₁(E)` for
every choice of `ζ` (`EdgeLift.kappaClass_eq_bock`, `EdgeLift.kappaClass_eq_sq`), that such a choice
exists, and that `κ_{ijl} = (-1)^{a_{ij}a_{jl}}` for the choice `ζ_{ij} = i^{a_{ij}}` on ordered
pairs (`exists_edgeLift`, `EdgeLift.kappa_ordered`).
-/
import HouseholderSeam.Bundle
import Mathlib.Analysis.Complex.Basic
import Mathlib.SetTheory.Cardinal.Order

namespace HouseholderSeam

open Set Topology Complex

/-! ### The group `μ₄` -/

/-- The isomorphism `ℤ/4 → μ₄`, `t ↦ i^t`. -/
noncomputable def i4 (t : ZMod 4) : ℂ := I ^ t.val

lemma z4_cases : ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide

lemma i4_zero : i4 0 = 1 := by simp [i4]
lemma i4_one : i4 1 = I := by rw [i4, show (1 : ZMod 4).val = 1 from rfl, pow_one]
lemma i4_two : i4 2 = -1 := by rw [i4, show (2 : ZMod 4).val = 2 from rfl, I_sq]
lemma i4_three : i4 3 = -I := by rw [i4, show (3 : ZMod 4).val = 3 from rfl, I_pow_three]

lemma i4_natCast (k : ℕ) : i4 (k : ZMod 4) = I ^ k := by
  rw [i4, ZMod.val_natCast, ← I_pow_eq_pow_mod]

lemma i4_add (s t : ZMod 4) : i4 (s + t) = i4 s * i4 t := by
  rw [i4, ZMod.val_add, ← I_pow_eq_pow_mod, pow_add, ← i4, ← i4]

lemma i4_ne_zero (t : ZMod 4) : i4 t ≠ 0 := pow_ne_zero _ I_ne_zero

lemma i4_neg (t : ZMod 4) : i4 (-t) = (i4 t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← i4_add, neg_add_cancel, i4_zero]

/-- `i^{2x} = (-1)^x`. -/
lemma i4_dbl (x : ZMod 2) : i4 (dbl x) = (pm x : ℂ) := by
  rcases z2_cases x with rfl | rfl
  · rw [show dbl 0 = 0 by decide, i4_zero, pm_zero, ofReal_one]
  · rw [show dbl 1 = 2 by decide, i4_two, pm_one, ofReal_neg, ofReal_one]

/-- `(i^t)² = (-1)^t`. -/
lemma i4_sq (t : ZMod 4) : i4 t ^ 2 = (pm (red t) : ℂ) := by
  rw [sq, ← i4_add, show t + t = dbl (red t) by revert t; decide, i4_dbl]

lemma exists_i4 {z : ℂ} (h : z ^ 4 = 1) : ∃ t, i4 t = z := by
  have h1 : (z - 1) * (z + 1) * ((z - I) * (z + I)) = 0 := by
    linear_combination h - (z ^ 2 - 1) * I_sq
  rcases mul_eq_zero.1 h1 with h2 | h2 <;> rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ⟨0, by rw [i4_zero]; exact (sub_eq_zero.1 h3).symm⟩
  · exact ⟨2, by rw [i4_two]; exact (eq_neg_of_add_eq_zero_left h3).symm⟩
  · exact ⟨1, by rw [i4_one]; exact (sub_eq_zero.1 h3).symm⟩
  · exact ⟨3, by rw [i4_three]; exact (eq_neg_of_add_eq_zero_left h3).symm⟩

lemma i4_injective : Function.Injective i4 := by
  intro s t h
  have h1 : i4 (s - t) = 1 := by
    rw [sub_eq_add_neg, i4_add, i4_neg, h, mul_inv_cancel₀ (i4_ne_zero t)]
  have hI := I_im
  rcases z4_cases (s - t) with h2 | h2 | h2 | h2 <;> rw [h2] at h1
  · exact sub_eq_zero.1 h2
  · rw [i4_one] at h1; rw [h1] at hI; simp at hI
  · rw [i4_two] at h1; norm_num at h1
  · rw [i4_three] at h1; have := congrArg im h1; simp at this

/-- The inverse of `i4` on `μ₄`. -/
noncomputable def log4 : ℂ → ZMod 4 := Function.invFun i4

lemma log4_i4 (t : ZMod 4) : log4 (i4 t) = t := Function.leftInverse_invFun i4_injective t

lemma i4_log4 {z : ℂ} (h : z ^ 4 = 1) : i4 (log4 z) = z := Function.invFun_eq (exists_i4 h)

/-- `μ₄` is discrete. -/
lemma continuousOn_log4 : ContinuousOn log4 {z | z ^ 4 = 1} := by
  have hf : ({z : ℂ | z ^ 4 = 1}).Finite :=
    (Set.finite_range i4).subset fun z hz => exists_i4 hz
  have := isDiscrete_iff_discreteTopology.1 hf.isDiscrete
  exact continuousOn_iff_continuous_domRestrict.2 continuous_of_discreteTopology

/-- The exponent of a sign: `z = (-1)^{sgnBit z}` for `z = 1` and `z = -1`. -/
noncomputable def sgnBit (z : ℂ) : ZMod 2 := half (log4 z)

lemma sgnBit_pm (x : ZMod 2) : sgnBit (pm x) = x := by
  rw [sgnBit, ← i4_dbl, log4_i4, half_dbl]

/-! ### Edge lifts -/

universe u

variable {X : Type u} [TopologicalSpace X] {n : Type} [Fintype n] [DecidableEq n]

/-- **Proposition 3.1**: a choice of `ζ_{ij} ∈ μ₄` on `U_i ∩ U_j`, locally constant, with
`ζ_{ij}² = det g_{ij}` and `ζ_{ji} = ζ_{ij}⁻¹`. -/
structure EdgeLift (T : OBundle X n) where
  /-- the edge lifts -/
  ζ : T.ι → T.ι → X → ℂ
  cont : ∀ i j, ContinuousOn (ζ i j) (T.U i ∩ T.U j)
  sq : ∀ i j x, x ∈ T.U i → x ∈ T.U j → ζ i j x ^ 2 = ((T.g i j x).det : ℂ)
  inv : ∀ i j x, x ∈ T.U i → x ∈ T.U j → ζ j i x = (ζ i j x)⁻¹

section

variable {T : OBundle X n} (e : EdgeLift T)

/-- The triple defect `κ_{ijl} = ζ_{ij} ζ_{jl} ζ_{li}`. -/
def EdgeLift.kappa (i j l : T.ι) (x : X) : ℂ := e.ζ i j x * e.ζ j l x * e.ζ l i x

/-- `ζ_{ij} ∈ μ₄`. -/
lemma EdgeLift.pow_four {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    e.ζ i j x ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, e.sq i j x hi hj, ← T.pm_bit hi hj, ← ofReal_pow, pow_two,
    pm_mul_self, ofReal_one]

/-- The exponent `c_{ij}` with `ζ_{ij} = i^{c_{ij}}`. -/
noncomputable def EdgeLift.expo (i j : T.ι) (x : X) : ZMod 4 := log4 (e.ζ i j x)

lemma EdgeLift.i4_expo {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    i4 (e.expo i j x) = e.ζ i j x := i4_log4 (e.pow_four hi hj)

lemma EdgeLift.continuousOn_expo (i j : T.ι) : ContinuousOn (e.expo i j) (T.U i ∩ T.U j) :=
  continuousOn_log4.comp (e.cont i j) fun _ hx => e.pow_four hx.1 hx.2

/-- The exponents reduce to the bits of `det g_{ij}`. -/
lemma EdgeLift.red_expo {i j : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) :
    red (e.expo i j x) = T.bit i j x := by
  apply pm_injective
  rw [T.pm_bit hi hj]
  have h := e.sq i j x hi hj
  rw [← e.i4_expo hi hj, i4_sq] at h
  exact_mod_cast h

lemma EdgeLift.kappa_eq_i4 {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) :
    e.kappa i j l x = i4 (dl e.expo i j l x) := by
  rw [kappa, e.inv i l x hi hl, ← e.i4_expo hi hj, ← e.i4_expo hj hl, ← e.i4_expo hi hl, ← i4_neg,
    ← i4_add, ← i4_add, dl]
  congr 1; ring

/-- The exponent of the triple defect: `κ_{ijl} = (-1)^{kbit_{ijl}}`. -/
noncomputable def EdgeLift.kbit (i j l : T.ι) (x : X) : ZMod 2 := sgnBit (e.kappa i j l x)

/-- The exponent of `κ` is obtained from `w₁(E) = [det g_{ij}]` by "lift, apply `δ`". -/
theorem EdgeLift.isBockstein_kbit : IsBockstein T.U T.bit e.kbit := by
  refine ⟨e.expo, e.continuousOn_expo, fun i j x hi hj => e.red_expo hi hj,
    fun i j l x hi hj hl => ?_⟩
  rw [kbit, sgnBit, e.kappa_eq_i4 hi hj hl, log4_i4]
  exact exists_isBockstein T.isCocycle1_bit (fun i j x hi hj => e.red_expo hi hj) i j l x hi hj hl

/-- **Proposition 3.1(1)**: `κ` takes values in `μ₂ = {1, -1}`. -/
theorem EdgeLift.kappa_eq {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) (hl : x ∈ T.U l) :
    e.kappa i j l x = (pm (e.kbit i j l x) : ℂ) := by
  have h := exists_isBockstein T.isCocycle1_bit (fun i j x hi hj => e.red_expo hi hj)
    i j l x hi hj hl
  rw [kbit, sgnBit, e.kappa_eq_i4 hi hj hl, log4_i4, ← i4_dbl, ← h]

lemma EdgeLift.kappa_sq {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j) (hl : x ∈ T.U l) :
    e.kappa i j l x ^ 2 = 1 := by
  rw [e.kappa_eq hi hj hl, ← ofReal_pow, pow_two, pm_mul_self, ofReal_one]

/-- **Proposition 3.1(1)**: `δκ = 1`. -/
theorem EdgeLift.kappa_cocycle {i j l p : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) (hp : x ∈ T.U p) : e.kappa j l p x * (e.kappa i l p x)⁻¹ * e.kappa i j p x *
      (e.kappa i j l x)⁻¹ = 1 := by
  rw [e.kappa_eq_i4 hj hl hp, e.kappa_eq_i4 hi hl hp, e.kappa_eq_i4 hi hj hp,
    e.kappa_eq_i4 hi hj hl, ← i4_neg, ← i4_neg, ← i4_add, ← i4_add, ← i4_add, ← i4_zero]
  congr 1; simp only [dl]; ring

/-- The class `[κ] ∈ H²(X; ℤ/2)` of the triple defect. -/
noncomputable def EdgeLift.kappaClass : H2 X (ZMod 2) :=
  H2.mk ⟨T.ι, T.U, T.cover, e.kbit, (e.isBockstein_kbit.cohomologous T.isCocycle1_bit).1⟩

/-- **Proposition 3.1(1)**, `[κ] = β(w₁(E))`, for every choice of the edge lifts. -/
theorem EdgeLift.kappaClass_eq_bock : e.kappaClass = T.w1.bock :=
  (H1.bock_mk ⟨T.ι, T.U, T.cover, T.bit, T.isCocycle1_bit⟩ e.isBockstein_kbit).symm

/-- **Proposition 3.1(1)**, `[κ] = w₁(E) ⌣ w₁(E)`, for every choice of the edge lifts. -/
theorem EdgeLift.kappaClass_eq_sq : e.kappaClass = T.w1.sq := by
  rw [kappaClass_eq_bock, H1.bock_eq_sq]

/-- The integral witness in the proof of **Proposition 3.1**, and **Theorem 9.1(1)**: if the edge
lifts of a triple are `i^{a}` with `a ∈ {0, 1}` on the ordered pairs `ij`, `jl`, `il`, then
`κ_{ijl} = (-1)^{a_{ij} a_{jl}} = θ(a_{ij}, a_{jl})`. -/
theorem EdgeLift.kappa_ordered {i j l : T.ι} {x : X} (hi : x ∈ T.U i) (hj : x ∈ T.U j)
    (hl : x ∈ T.U l) (h1 : e.ζ i j x = I ^ (T.bit i j x).val)
    (h2 : e.ζ j l x = I ^ (T.bit j l x).val)
    (h3 : e.ζ i l x = I ^ (T.bit i l x).val) :
    e.kappa i j l x = (pm (T.bit i j x * T.bit j l x) : ℂ) := by
  have h : ∀ t : ZMod 2, I ^ t.val = i4 (lift4 t) := fun t => (i4_natCast _).symm
  rw [kappa, e.inv i l x hi hl, h1, h2, h3, h, h, h, ← i4_neg, ← i4_add, ← i4_add, ← i4_dbl,
    ← lift4_add, T.isCocycle1_bit.add i j l x hi hj hl, sub_eq_add_neg]

end

/-- Edge lifts exist: on a cover with a linearly ordered index set there is a choice with
`ζ_{ij} = i^{a_{ij}}` for `i < j`, where `det g_{ij} = (-1)^{a_{ij}}`. -/
theorem exists_edgeLift (T : OBundle X n) [LinearOrder T.ι] :
    ∃ e : EdgeLift T, ∀ i j x, i < j → e.ζ i j x = I ^ (T.bit i j x).val := by
  have hb := T.isCocycle1_bit
  have h : ∀ t : ZMod 2, I ^ t.val = i4 (lift4 t) := fun t => (i4_natCast _).symm
  let c : T.ι → T.ι → X → ZMod 4 := fun i j x =>
    if i = j then 0 else if i < j then lift4 (T.bit i j x) else -lift4 (T.bit j i x)
  have hc : ∀ i j, ContinuousOn (c i j) (T.U i ∩ T.U j) := by
    intro i j
    simp only [c]
    split_ifs
    · exact continuousOn_const
    · exact cont1 lift4 (hb.cont i j)
    · exact cont1 (fun t => -lift4 t) (inter_comm (T.U i) _ ▸ hb.cont j i)
  have hr : ∀ i j x, x ∈ T.U i → x ∈ T.U j → red (c i j x) = T.bit i j x := by
    intro i j x hi hj
    simp only [c]
    split_ifs with h1
    · subst h1; rw [map_zero, hb.self hi]
    · exact red_lift4 _
    · rw [hb.symm hi hj, map_neg, red_lift4, neg_neg]
  refine ⟨⟨fun i j x => i4 (c i j x), fun i j => cont1 i4 (hc i j), fun i j x hi hj => ?_,
    fun i j x hi hj => ?_⟩, fun i j x hij => ?_⟩
  · rw [i4_sq, hr i j x hi hj, T.pm_bit hi hj]
  · rw [← i4_neg]
    congr 1
    simp only [c]
    rcases lt_trichotomy i j with h1 | h1 | h1
    · rw [ite_eq_right h1.ne', ite_eq_right h1.not_gt, ite_eq_right h1.ne, ite_eq_left h1]
    · subst h1; simp
    · rw [ite_eq_right h1.ne, ite_eq_left h1, ite_eq_right h1.ne', ite_eq_right h1.not_gt, neg_neg]
  · change i4 (c i j x) = _
    simp only [c]
    rw [ite_eq_right hij.ne, ite_eq_left hij, h]

/-- Edge lifts exist for every bundle. -/
theorem nonempty_edgeLift (T : OBundle X n) : Nonempty (EdgeLift T) := by
  classical
  let := linearOrderOfSTO (WellOrderingRel (α := T.ι))
  exact (exists_edgeLift T).nonempty

end HouseholderSeam
