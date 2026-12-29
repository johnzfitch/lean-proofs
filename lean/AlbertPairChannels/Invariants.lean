/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", the space
of `F₄`-invariant forms in four arguments on `V` and on `J`: an invariant form on `J` is determined
by sixteen of its values (`inv4_J`), and an invariant form on `V` by five (`inv4_V`).

The derivative at `0` of the rotation in the coordinates 1, 2 is the derivation `rotD`. An invariant
form satisfies `T(D x, y, z, w) + T(x, D y, z, w) + T(x, y, D z, w) + T(x, y, z, D w) = 0` for
`D = rotD`. With the permutations and signs of the frame these are the relations of
`Certificate.lean`.
-/
import AlbertPairChannels.Certificate
import AlbertPairChannels.Traceless
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-! ### The derivative of the rotation -/

/-- The derivative at `0` of the rotation in the coordinates 1, 2. -/
noncomputable def rotD : J →ₗ[ℝ] J where
  toFun x := J.mk ![-2 * (x.en 2).re, 2 * (x.en 2).re, 0]
    ![star (x.en 1), -star (x.en 0), (x.dg 0 - x.dg 1) • 1]
  map_add' x y := J.ext (fun k => by fin_cases k <;> simp <;> ring) fun k => by
    fin_cases k <;> simp <;> module
  map_smul' r x := J.ext (fun k => by fin_cases k <;> simp <;> ring) fun k => by
    fin_cases k <;> simp [oct_star_smul, smul_smul, mul_sub]

lemma rot_eq (φ : ℝ) (x : J) : rot φ x =
    (Real.cos φ ^ 2) • J.mk ![x.dg 0, x.dg 1, 0] ![0, 0, x.en 2] +
    (Real.sin φ ^ 2) • J.mk ![x.dg 1, x.dg 0, 0] ![0, 0, -star (x.en 2)] +
    (Real.cos φ * Real.sin φ) • J.mk ![-2 * (x.en 2).re, 2 * (x.en 2).re, 0]
      ![0, 0, (x.dg 0 - x.dg 1) • 1] +
    Real.cos φ • J.mk 0 ![x.en 0, x.en 1, 0] +
    Real.sin φ • J.mk 0 ![star (x.en 1), -star (x.en 0), 0] +
    J.mk ![0, 0, x.dg 2] 0 := by
  refine J.ext (fun k => ?_) fun k => ?_
  · fin_cases k
    · refine (dg_rot_zero φ x).trans ?_; simp; ring
    · refine (dg_rot_one φ x).trans ?_; simp; ring
    · refine (dg_rot_two φ x).trans ?_; simp
  · fin_cases k
    · refine (en_rot_zero φ x).trans ?_; simp
    · refine (en_rot_one φ x).trans ?_; simp [sub_eq_add_neg]
    · refine (en_rot_two φ x).trans ?_
      simp only [ofR_eq_smul]; simp [smul_smul]; module

lemma rot_zero (x : J) : rot 0 x = x := by
  rw [rot_eq]
  refine J.ext (fun k => ?_) fun k => ?_ <;> fin_cases k <;> simp

lemma hasDerivAt_rot (x : J) : HasDerivAt (fun φ => rot φ x) (rotD x) 0 := by
  have h : (fun φ => rot φ x) = _ := funext fun φ => rot_eq φ x
  rw [h]
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  refine ((((((hc.pow 2).smul_const _).add ((hs.pow 2).smul_const _)).add
    ((hc.mul hs).smul_const _)).add (hc.smul_const _)).add (hs.smul_const _)).add_const _
    |>.congr_deriv ?_
  refine J.ext (fun k => ?_) fun k => ?_ <;> fin_cases k <;> simp [rotD]

/-! ### Invariant forms -/

/-- Forms in four arguments on a real vector space. -/
abbrev Form4 (W : Type*) [AddCommGroup W] [Module ℝ W] : Type _ :=
  W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ

section deriv

/-- A form in two arguments as a continuous map. -/
noncomputable def toC2 : (J →ₗ[ℝ] J →ₗ[ℝ] ℝ) →ₗ[ℝ] J →L[ℝ] J →L[ℝ] ℝ where
  toFun T := (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ T).toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A form in three arguments as a continuous map. -/
noncomputable def toC3 : (J →ₗ[ℝ] J →ₗ[ℝ] J →ₗ[ℝ] ℝ) →ₗ[ℝ] J →L[ℝ] J →L[ℝ] J →L[ℝ] ℝ where
  toFun T := (toC2 ∘ₗ T).toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A form in four arguments as a continuous map. -/
noncomputable def toC4 (T : Form4 J) : J →L[ℝ] J →L[ℝ] J →L[ℝ] J →L[ℝ] ℝ :=
  (toC3 ∘ₗ T).toContinuousLinearMap

lemma toC4_apply (T : Form4 J) (x y z w : J) : toC4 T x y z w = T x y z w := rfl

set_option maxSynthPendingDepth 10 in
/-- The infinitesimal form of the invariance under a curve of automorphisms through `1` with the
derivative `D`. -/
lemma form4_deriv {T : Form4 J} (hinv : ∀ (g : F4) x y z w, T (g x) (g y) (g z) (g w) = T x y z w)
    {γ : ℝ → F4} {D : J → J} (h0 : ∀ x, γ 0 x = x)
    (hD : ∀ x, HasDerivAt (fun t => γ t x) (D x) 0) (x y z w : J) :
    T (D x) y z w + T x (D y) z w + T x y (D z) w + T x y z (D w) = 0 := by
  set S := toC4 T with hS
  have a1 : HasDerivAt (fun t => S (γ t x)) (S (D x)) 0 := by
    have := (hasDerivAt_const (0 : ℝ) S).clm_apply (hD x)
    rwa [zero_apply, zero_add] at this
  have a2 : HasDerivAt (fun t => S (γ t x) (γ t y)) (S (D x) (γ 0 y) + S (γ 0 x) (D y)) 0 :=
    a1.clm_apply (hD y)
  have a3 : HasDerivAt (fun t => S (γ t x) (γ t y) (γ t z))
      ((S (D x) (γ 0 y) + S (γ 0 x) (D y)) (γ 0 z) + S (γ 0 x) (γ 0 y) (D z)) 0 :=
    a2.clm_apply (hD z)
  have a4 : HasDerivAt (fun t => S (γ t x) (γ t y) (γ t z) (γ t w))
      (((S (D x) (γ 0 y) + S (γ 0 x) (D y)) (γ 0 z) + S (γ 0 x) (γ 0 y) (D z)) (γ 0 w) +
        S (γ 0 x) (γ 0 y) (γ 0 z) (D w)) 0 := a3.clm_apply (hD w)
  have h2 : (fun t : ℝ => S (γ t x) (γ t y) (γ t z) (γ t w)) = fun _ => T x y z w :=
    funext fun t => hinv (γ t) x y z w
  rw [h2] at a4
  have h3 := a4.unique (hasDerivAt_const (0 : ℝ) (T x y z w))
  rw [h0, h0, h0, h0] at h3
  exact h3

end deriv

/-! ### The values of an invariant form on the six matrices -/

/-- The values of a form on the six matrices. -/
noncomputable def val (T : Form4 J) (I : Idx) : ℝ := T (vv I.1) (vv I.2.1) (vv I.2.2.1) (vv I.2.2.2)

lemma rotD_vv (i : Fin 6) : rotD (vv i) = ((dA i).map fun p => (p.1 : ℝ) • vv p.2).sum := by
  refine J.ext (fun k => ?_) fun k => ?_ <;> fin_cases i <;> fin_cases k <;>
    simp [rotD, vv, dA, dg_E, en_cell, star_one_oct]

lemma cyc_vv (i : Fin 6) : cyc 1 (vv i) = vv (cycI i) := by
  refine J.ext (fun k => ?_) fun k => ?_ <;> fin_cases i <;> fin_cases k <;>
    simp [vv, cycI, dg_E, en_cell]

lemma swap_vv (i : Fin 6) : swap (vv i) = vv (swpI i) := by
  refine J.ext (fun k => ?_) fun k => ?_ <;> fin_cases i <;> fin_cases k <;>
    simp [vv, swpI, dg_E, en_cell, star_one_oct, (by decide : (-1 : Fin 3) = 2),
      (by decide : (-2 : Fin 3) = 1)]

/-- The value of the relation of the rotation. -/
lemma ev_row_zero {T : Form4 J}
    (hinv : ∀ (g : F4) x y z w, T (g x) (g y) (g z) (g w) = T x y z w) (I : Idx) :
    ev (val T) (row (0, I)) = 0 := by
  obtain ⟨i, j, k, l⟩ := I
  have h := form4_deriv hinv rot_zero hasDerivAt_rot (vv i) (vv j) (vv k) (vv l)
  have hl : ∀ (f : J →ₗ[ℝ] ℝ) (r : List (ℤ × Fin 6)),
      f ((r.map fun p => (p.1 : ℝ) • vv p.2).sum) = (r.map fun p => (p.1 : ℝ) * f (vv p.2)).sum :=
    fun f r => by
      rw [map_list_sum, List.map_map]
      congr 1
      exact List.map_congr_left fun p _ => map_smul f _ _
  have e1 : T (rotD (vv i)) (vv j) (vv k) (vv l) =
      ev (val T) ((dA i).map fun p => (p.1, (p.2, j, k, l))) := by
    rw [rotD_vv, ev, List.map_map]
    exact hl (((T.flip (vv j)).flip (vv k)).flip (vv l)) (dA i)
  have e2 : T (vv i) (rotD (vv j)) (vv k) (vv l) =
      ev (val T) ((dA j).map fun p => (p.1, (i, p.2, k, l))) := by
    rw [rotD_vv, ev, List.map_map]
    exact hl (((T (vv i)).flip (vv k)).flip (vv l)) (dA j)
  have e3 : T (vv i) (vv j) (rotD (vv k)) (vv l) =
      ev (val T) ((dA k).map fun p => (p.1, (i, j, p.2, l))) := by
    rw [rotD_vv, ev, List.map_map]
    exact hl ((T (vv i) (vv j)).flip (vv l)) (dA k)
  have e4 : T (vv i) (vv j) (vv k) (rotD (vv l)) =
      ev (val T) ((dA l).map fun p => (p.1, (i, j, k, p.2))) := by
    rw [rotD_vv, ev, List.map_map]
    exact hl (T (vv i) (vv j) (vv k)) (dA l)
  have ha : ∀ a b : List (ℤ × Idx), ev (val T) (a ++ b) = ev (val T) a + ev (val T) b :=
    fun a b => by rw [ev, ev, ev, List.map_append, List.sum_append]
  rw [row, ha, ha, ha, ← e1, ← e2, ← e3, ← e4, ← add_assoc, ← add_assoc, h]

/-- The sign of the six matrices under the conjugation with the diagonal matrix with one entry `-1`,
at the place `j`. -/
def sgv (j : Fin 3) : Fin 6 → ℤ := ![1, 1, 1, sgn j 0, sgn j 1, sgn j 2]

lemma vv_sign (j : Fin 3) : ∃ f : F4, ∀ i, f (vv i) = (sgv j i : ℝ) • vv i := by
  obtain ⟨f, A, hf, hA⟩ := exists_sign j
  refine ⟨f, fun i => ?_⟩
  fin_cases i <;> simp [vv, sgv, hf.map_E, hf.map_cell, hA, cell_smul]

lemma exists_dead (I : Idx) (hI : dead I = true) :
    ∃ j, sgv j I.1 * (sgv j I.2.1 * (sgv j I.2.2.1 * sgv j I.2.2.2)) = -1 := by
  revert I; decide +kernel

lemma val_dead {T : Form4 J}
    (hinv : ∀ (g : F4) x y z w, T (g x) (g y) (g z) (g w) = T x y z w) (I : Idx)
    (hI : dead I = true) : val T I = 0 := by
  obtain ⟨j, hj⟩ := exists_dead I hI
  obtain ⟨f, hf⟩ := vv_sign j
  have h := hinv f (vv I.1) (vv I.2.1) (vv I.2.2.1) (vv I.2.2.2)
  simp only [hf, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hj' : (sgv j I.1 : ℝ) * (sgv j I.2.1 * (sgv j I.2.2.1 * sgv j I.2.2.2)) = -1 := by
    exact_mod_cast hj
  rw [val]
  linear_combination (-1 / 2 : ℝ) * h +
    (T (vv I.1) (vv I.2.1) (vv I.2.2.1) (vv I.2.2.2) / 2) * hj'

/-- An invariant form in four arguments on `J` that is zero at the sixteen quadruples of `freeJ` is
zero. -/
theorem inv4_J {T : Form4 J} (hinv : ∀ (g : F4) x y z w, T (g x) (g y) (g z) (g w) = T x y z w)
    (h : ∀ I ∈ freeJ, val T I = 0) : T = 0 := by
  have hc : ∀ I, val T (mapI cycI I) = val T I := fun I => by
    simp only [val, mapI, ← cyc_vv, hinv]
  have hs : ∀ I, val T (mapI swpI I) = val T I := fun I => by
    simp only [val, mapI, ← swap_vv, hinv]
  have hg := good_startSet hc hs (val_dead hinv) freeJ h
  have := runProg_sound hc hs progJ (fun e he => by
    rw [runProg_J.2 e he]; exact ev_row_zero hinv _) hg runProg_J.1
  exact inv4_ext T hinv fun i j k l => good_all this (i, j, k, l)

/-- An invariant form in four arguments on `J` that is zero when one of the arguments is `e`, and at
the five quadruples of `freeV`, is zero. -/
theorem inv4_V {T : Form4 J} (hinv : ∀ (g : F4) x y z w, T (g x) (g y) (g z) (g w) = T x y z w)
    (h1 : ∀ y z w, T 1 y z w = 0) (h2 : ∀ x z w, T x 1 z w = 0) (h3 : ∀ x y w, T x y 1 w = 0)
    (h4 : ∀ x y z, T x y z 1 = 0) (h : ∀ I ∈ freeV, val T I = 0) : T = 0 := by
  have hc : ∀ I, val T (mapI cycI I) = val T I := fun I => by
    simp only [val, mapI, ← cyc_vv, hinv]
  have hs : ∀ I, val T (mapI swpI I) = val T I := fun I => by
    simp only [val, mapI, ← swap_vv, hinv]
  have h0 : (1 : J) = vv 0 + vv 1 + vv 2 := by rw [← sum_E, Fin.sum_univ_three]; rfl
  have hg := good_startSet hc hs (val_dead hinv) freeV h
  have := runProg_sound hc hs progV (fun e he => by
    obtain ⟨e, ⟨i, j, k, l⟩, J⟩ := e
    fin_cases e
    · exact ev_row_zero hinv _
    · have := h1 (vv j) (vv k) (vv l)
      rw [h0, map_add, map_add] at this
      simpa [row, ev, val, add_assoc] using this
    · have := h2 (vv i) (vv k) (vv l)
      rw [h0, map_add, map_add] at this
      simpa [row, ev, val, add_assoc] using this
    · have := h3 (vv i) (vv j) (vv l)
      rw [h0, map_add, map_add] at this
      simpa [row, ev, val, add_assoc] using this
    · have := h4 (vv i) (vv j) (vv k)
      rw [h0, map_add, map_add] at this
      simpa [row, ev, val, add_assoc] using this) hg runProg_V
  exact inv4_ext T hinv fun i j k l => good_all this (i, j, k, l)

end AlbertPairChannels
