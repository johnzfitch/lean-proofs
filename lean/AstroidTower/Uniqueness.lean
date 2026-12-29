/-
"The Astroid Tower", Proposition 7.1: among the Lamé curves `|x|^r + |y|^r = 1` and the regular
hypocycloids, up to similarity, the astroid is the only common member; the symmetry group of a Lamé
curve with `r ≠ 2` is the dihedral group `D₄`, that of the hypocycloid with `ν` cusps is `D_ν`.

Both kinds of curve have finitely many points at maximal distance from `0`, and these are the
solutions of an equation `z^n = t` with `t` real: `n = 4` for the Lamé curves, `n = ν` for the
hypocycloids. Their mean is `0`, so a similarity between two such curves fixes `0` and carries the
outermost points of one to those of the other. This gives `ν = 4` in place of the paper's comparison
of groups, and it also gives the symmetry groups. The index `r = 2/3` follows from the ratio of the
smallest to the largest distance from `0`. Here `r > 0`; for `r < 0` the curve is unbounded, and its
symmetry group is found in `LameSymmetry.lean`.
-/
import AstroidTower.Curves
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace AstroidTower

open Complex Finset

/-! ### Solutions of `z^n = t` -/

lemma pow_eq_iff {n : ℕ} (hn : n ≠ 0) {t z₀ : ℂ} (ht : t ≠ 0) (h₀ : z₀ ^ n = t) {z : ℂ} :
    z ^ n = t ↔ ∃ k ∈ range n, z = z₀ * exp (2 * Real.pi * I / n) ^ k := by
  have hζ := Complex.isPrimitiveRoot_exp n hn
  have hz₀ : z₀ ≠ 0 := by rintro rfl; rw [zero_pow hn] at h₀; exact ht h₀.symm
  constructor
  · intro h
    have h1 : (z / z₀) ^ n = 1 := by rw [div_pow, h, h₀, div_self ht]
    have : NeZero n := ⟨hn⟩
    obtain ⟨k, hk, hk'⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨k, mem_range.2 hk, by rw [hk']; field_simp⟩
  · rintro ⟨k, -, rfl⟩
    rw [mul_pow, h₀, ← pow_mul, mul_comm k, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

lemma ncard_pow_eq {n : ℕ} (hn : n ≠ 0) {t : ℂ} (ht : t ≠ 0) : {z : ℂ | z ^ n = t}.ncard = n := by
  obtain ⟨z₀, h₀⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.pos_of_ne_zero hn)
  have hz₀ : z₀ ≠ 0 := by rintro rfl; rw [zero_pow hn] at h₀; exact ht h₀.symm
  have hζ := Complex.isPrimitiveRoot_exp n hn
  have e : {z : ℂ | z ^ n = t} =
      ((range n).image fun k => z₀ * exp (2 * Real.pi * I / n) ^ k : Finset ℂ) := by
    ext z
    rw [Set.mem_ofPred_eq, pow_eq_iff hn ht h₀]
    simp only [coe_image, Set.mem_image, mem_coe]
    exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩
  rw [e, Set.ncard_coe_finset, card_image_of_injOn, card_range]
  intro i hi j hj hij
  exact hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) (mul_left_cancel₀ hz₀ hij)

/-- If the affine image `b + c L z` of a set lies in the disc of radius `R` about `0`, and the set
contains the solutions of `z^n = t`, all of absolute value `M`, then `|b|² + c² M² ≤ R²`. -/
lemma norm_center_le {S : Set ℂ} {n : ℕ} (hn : 2 ≤ n) {t : ℂ} (ht : t ≠ 0) {M : ℝ}
    (hS : ∀ z, z ^ n = t → z ∈ S ∧ ‖z‖ = M) {b : ℂ} {c R : ℝ} (L : ℂ ≃ₗᵢ[ℝ] ℂ)
    (h : ∀ z ∈ S, ‖b + (c : ℂ) * L z‖ ≤ R) : ‖b‖ ^ 2 + (c * M) ^ 2 ≤ R ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨z₀, h₀⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.pos_of_ne_zero hn0)
  set ζ := exp (2 * Real.pi * I / n) with hζ'
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have h1 : ∀ k ∈ range n, z₀ * ζ ^ k ∈ S ∧ ‖z₀ * ζ ^ k‖ = M := fun k hk =>
    hS _ ((pow_eq_iff hn0 ht h₀).2 ⟨k, hk, rfl⟩)
  have h2 : ∑ k ∈ range n, z₀ * ζ ^ k = 0 := by
    rw [← mul_sum, hζ.geom_sum_eq_zero (by omega), mul_zero]
  have h3 : ∑ k ∈ range n, ‖b + (c : ℂ) * L (z₀ * ζ ^ k)‖ ^ 2 =
      n * (‖b‖ ^ 2 + (c * M) ^ 2) := by
    have e : ∀ k ∈ range n, ‖b + (c : ℂ) * L (z₀ * ζ ^ k)‖ ^ 2 =
        (‖b‖ ^ 2 + (c * M) ^ 2) + 2 * inner ℝ b ((c : ℂ) * L (z₀ * ζ ^ k)) := by
      intro k hk
      rw [norm_add_sq_real, norm_mul, L.norm_map, (h1 k hk).2, Complex.norm_real, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [sum_congr rfl e, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      ← inner_sum, ← mul_sum, ← map_sum, h2, map_zero, mul_zero, inner_zero_right, mul_zero,
      add_zero]
  have h4 : ∑ k ∈ range n, ‖b + (c : ℂ) * L (z₀ * ζ ^ k)‖ ^ 2 ≤ n * R ^ 2 := by
    calc _ ≤ ∑ _k ∈ range n, R ^ 2 := sum_le_sum fun k hk =>
          pow_le_pow_left₀ (norm_nonneg _) (h _ (h1 k hk).1) 2
      _ = n * R ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [h3] at h4
  exact le_of_mul_le_mul_left h4 (by exact_mod_cast Nat.pos_of_ne_zero hn0)

/-- `S` lies in the disc of radius `M` about `0`, and it contains the `n` solutions of `z^n = t`,
which are points of absolute value `M`. -/
structure IsRound (S : Set ℂ) (M : ℝ) (n : ℕ) (t : ℂ) : Prop where
  two_le : 2 ≤ n
  ne_zero : t ≠ 0
  le : ∀ z ∈ S, ‖z‖ ≤ M
  mem : ∀ z, z ^ n = t → z ∈ S ∧ ‖z‖ = M

lemma IsRound.nonneg {S : Set ℂ} {M : ℝ} {n : ℕ} {t : ℂ} (h : IsRound S M n t) : 0 ≤ M := by
  obtain ⟨z₀, h₀⟩ := IsAlgClosed.exists_pow_nat_eq t (by have := h.two_le; omega : 0 < n)
  exact (norm_nonneg z₀).trans_eq (h.mem z₀ h₀).2

/-- An affine similarity between two such sets fixes `0` and scales the radius. -/
lemma center_eq {S₁ S₂ : Set ℂ} {M₁ M₂ : ℝ} {n₁ n₂ : ℕ} {t₁ t₂ : ℂ} (h₁ : IsRound S₁ M₁ n₁ t₁)
    (h₂ : IsRound S₂ M₂ n₂ t₂) {b : ℂ} {c : ℝ} (hc : 0 < c) (L : ℂ ≃ₗᵢ[ℝ] ℂ)
    (h : S₁ = (fun z => b + (c : ℂ) * L z) '' S₂) : b = 0 ∧ M₁ = c * M₂ := by
  have i1 := norm_center_le h₂.two_le h₂.ne_zero h₂.mem (b := b) (c := c) (R := M₁) L
    fun z hz => h₁.le _ (h ▸ Set.mem_image_of_mem _ hz)
  have i2 := norm_center_le h₁.two_le h₁.ne_zero h₁.mem (b := -b) (c := 1) (R := c * M₂)
    (LinearIsometryEquiv.refl ℝ ℂ) fun w hw => by
      rw [h] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      have : -b + ((1 : ℝ) : ℂ) * (LinearIsometryEquiv.refl ℝ ℂ) (b + (c : ℂ) * L z) =
          (c : ℂ) * L z := by simp
      rw [this, norm_mul, L.norm_map, Complex.norm_real, Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left (h₂.le z hz) hc.le
  rw [norm_neg, one_mul] at i2
  have h0 : ‖b‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  refine ⟨by simpa using h0, ?_⟩
  have h3 : M₁ ^ 2 = (c * M₂) ^ 2 := le_antisymm (by linarith) (by linarith)
  exact (sq_eq_sq₀ h₁.nonneg (mul_nonneg hc.le h₂.nonneg)).1 h3

/-- Every isometry of the plane is `z ↦ e 0 + L z` with `L` linear. -/
lemma isometry_affine (e : ℂ ≃ᵢ ℂ) : ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z, e z = e 0 + L z :=
  ⟨e.toRealLinearIsometryEquiv, fun z => by
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]; ring⟩

/-! ### The dihedral groups and the symmetry group of a plane set -/

/-- The symmetry group of a plane set: the isometries of the plane that map it onto itself. -/
def symmetryGroup (S : Set ℂ) : Subgroup (ℂ ≃ᵢ ℂ) where
  carrier := {e | e '' S = S}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [IsometryEquiv.coe_mul, Set.image_comp, hb, ha]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    conv_lhs => rw [← ha]
    rw [← Set.image_comp, ← IsometryEquiv.coe_mul, inv_mul_cancel, IsometryEquiv.coe_one,
      Set.image_id]

/-- The dihedral group `D_n` as a group of isometries of the plane: `r i` is the rotation about `0`
by `2π i/n`, and `sr i` is that rotation followed by the reflection in the real axis. -/
noncomputable def dihedralHom (n : ℕ) [NeZero n] : DihedralGroup n →* (ℂ ≃ᵢ ℂ) :=
  MonoidHom.mk' (fun g => match g with
    | .r i => (rotation (ZMod.toCircle i)).toIsometryEquiv
    | .sr i => conjLIE.toIsometryEquiv * (rotation (ZMod.toCircle i)).toIsometryEquiv) (by
      have h1 : ∀ (i : ZMod n) (z : ℂ), (rotation (ZMod.toCircle i)).toIsometryEquiv z =
        (ZMod.toCircle i : ℂ) * z := fun i z => rfl
      have h2 : ∀ z : ℂ, conjLIE.toIsometryEquiv z = (starRingEnd ℂ) z := fun z => rfl
      have h3 : ∀ i j : ZMod n, (ZMod.toCircle (i - j) : ℂ) =
          ZMod.toCircle i * (starRingEnd ℂ) (ZMod.toCircle j) := fun i j => by
        rw [AddChar.map_sub_eq_div, Circle.coe_div, div_eq_mul_inv, ← Circle.coe_inv,
          Circle.coe_inv_eq_conj]
      have h4 : ∀ i j : ZMod n, (ZMod.toCircle (i + j) : ℂ) = ZMod.toCircle i * ZMod.toCircle j :=
        fun i j => by rw [AddChar.map_add_eq_mul, Circle.coe_mul]
      rintro (i | i) (j | j) <;> ext z
      · simp only [DihedralGroup.r_mul_r, IsometryEquiv.coe_mul, Function.comp, h1, h4]; ring
      · simp only [DihedralGroup.r_mul_sr, IsometryEquiv.coe_mul, Function.comp, h1, h2, h3,
          map_mul, conj_conj]; ring
      · simp only [DihedralGroup.sr_mul_r, IsometryEquiv.coe_mul, Function.comp, h1, h2, h4,
          map_mul]; ring
      · simp only [DihedralGroup.sr_mul_sr, IsometryEquiv.coe_mul, Function.comp, h1, h2, h3,
          map_mul, conj_conj]; ring)

lemma dihedralHom_r (n : ℕ) [NeZero n] (i : ZMod n) (z : ℂ) :
    dihedralHom n (.r i) z = (ZMod.toCircle i : ℂ) * z := rfl

lemma dihedralHom_sr (n : ℕ) [NeZero n] (i : ZMod n) (z : ℂ) :
    dihedralHom n (.sr i) z = (starRingEnd ℂ) ((ZMod.toCircle i : ℂ) * z) := rfl

/-- The `2n` isometries are different, so the image of `dihedralHom` is a copy of `D_n`. -/
theorem dihedralHom_injective (n : ℕ) [NeZero n] : Function.Injective (dihedralHom n) := by
  have hne : ∀ i : ZMod n, (ZMod.toCircle i : ℂ) ≠ 0 := fun i => Circle.coe_ne_zero _
  rintro (i | i) (j | j) h
  · have h1 := DFunLike.congr_fun h 1
    rw [dihedralHom_r, dihedralHom_r, mul_one, mul_one] at h1
    rw [ZMod.injective_toCircle (Circle.ext h1)]
  · exfalso
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h I
    rw [dihedralHom_r, dihedralHom_sr, mul_one, mul_one] at h1
    rw [dihedralHom_r, dihedralHom_sr, map_mul, conj_I, ← h1] at h2
    have h3 := mul_left_cancel₀ (hne i) h2
    exact I_ne_zero (self_eq_neg.1 h3)
  · exfalso
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h I
    rw [dihedralHom_r, dihedralHom_sr, mul_one, mul_one] at h1
    rw [dihedralHom_r, dihedralHom_sr, map_mul, conj_I, h1] at h2
    have h3 := mul_left_cancel₀ (hne j) h2
    exact I_ne_zero (self_eq_neg.1 h3.symm)
  · have h1 := DFunLike.congr_fun h 1
    rw [dihedralHom_sr, dihedralHom_sr, mul_one, mul_one] at h1
    rw [ZMod.injective_toCircle (Circle.ext ((starRingEnd ℂ).injective h1))]

lemma toCircle_pow (n : ℕ) [NeZero n] (i : ZMod n) : (ZMod.toCircle i : ℂ) ^ n = 1 := by
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one, Circle.coe_one]

lemma exists_toCircle (n : ℕ) [NeZero n] {a : ℂ} (ha : a ^ n = 1) :
    ∃ i : ZMod n, (ZMod.toCircle i : ℂ) = a := by
  obtain ⟨k, -, hk⟩ := (pow_eq_iff (NeZero.ne n) one_ne_zero (one_pow n)).1 ha
  refine ⟨k, ?_⟩
  rw [ZMod.toCircle_natCast, hk, one_mul, ← Complex.exp_nat_mul]
  congr 1; ring

/-- A linear isometry that carries one solution of `z^n = t`, `t` real, to another one belongs to
`D_n`. -/
lemma exists_dihedral {n : ℕ} [NeZero n] {t z₀ : ℂ} (h0 : t ≠ 0) (ht : (starRingEnd ℂ) t = t)
    (h₀ : z₀ ^ n = t) {L : ℂ ≃ₗᵢ[ℝ] ℂ} (h2 : (L z₀) ^ n = t) :
    ∃ g : DihedralGroup n, ∀ z, dihedralHom n g z = L z := by
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex L
  · have h3 : (a : ℂ) ^ n = 1 := by
      rw [ha, rotation_apply, mul_pow, h₀] at h2
      exact mul_right_cancel₀ h0 (h2.trans (one_mul t).symm)
    obtain ⟨i, hi⟩ := exists_toCircle n h3
    exact ⟨.r i, fun z => by rw [dihedralHom_r, hi, ha, rotation_apply]⟩
  · have h4 : ∀ z, L z = a * (starRingEnd ℂ) z := fun z => by rw [ha]; rfl
    have h3 : (a : ℂ) ^ n = 1 := by
      rw [h4, mul_pow, ← map_pow, h₀, ht] at h2
      exact mul_right_cancel₀ h0 (h2.trans (one_mul t).symm)
    obtain ⟨i, hi⟩ := exists_toCircle n (a := (starRingEnd ℂ) (a : ℂ)) (by
      rw [← map_pow, h3, map_one])
    exact ⟨.sr i, fun z => by rw [dihedralHom_sr, hi, h4, map_mul, conj_conj]⟩

/-- A set that is invariant under conjugation and the rotations of order `n` has the symmetries
`D_n`. -/
lemma dihedral_le {S : Set ℂ} {n : ℕ} [NeZero n] (hrot : ∀ a : ℂ, a ^ n = 1 → ∀ z ∈ S, a * z ∈ S)
    (hconj : ∀ z ∈ S, (starRingEnd ℂ) z ∈ S) : (dihedralHom n).range ≤ symmetryGroup S := by
  have sub : ∀ g : DihedralGroup n, ∀ z ∈ S, dihedralHom n g z ∈ S := by
    rintro (i | i) z hz
    · rw [dihedralHom_r]; exact hrot _ (toCircle_pow n i) z hz
    · rw [dihedralHom_sr]; exact hconj _ (hrot _ (toCircle_pow n i) z hz)
  rintro _ ⟨g, rfl⟩
  refine Set.Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩; exact sub g z hz
  · refine ⟨dihedralHom n g⁻¹ z, sub _ z hz, ?_⟩
    rw [← Function.comp_apply (f := dihedralHom n g), ← IsometryEquiv.coe_mul, ← map_mul,
      mul_inv_cancel, map_one]
    rfl

/-- A round set whose outermost points are exactly the solutions of `z^n = t`, `t` real, and which
is invariant under conjugation and the rotations of order `n`, has the symmetry group `D_n`. -/
lemma symmetryGroup_eq {S : Set ℂ} {M : ℝ} {n : ℕ} [NeZero n] {t : ℂ} (h : IsRound S M n t)
    (ht : (starRingEnd ℂ) t = t) (hout : ∀ z ∈ S, ‖z‖ = M → z ^ n = t)
    (hrot : ∀ a : ℂ, a ^ n = 1 → ∀ z ∈ S, a * z ∈ S) (hconj : ∀ z ∈ S, (starRingEnd ℂ) z ∈ S) :
    symmetryGroup S = (dihedralHom n).range := by
  refine le_antisymm (fun e he => ?_) (dihedral_le hrot hconj)
  have he : e '' S = S := he
  obtain ⟨L, hL⟩ := isometry_affine e
  have h1 : S = (fun z => e 0 + ((1 : ℝ) : ℂ) * L z) '' S := by
    conv_lhs => rw [← he]
    refine Set.image_congr fun z _ => ?_
    rw [hL z, ofReal_one, one_mul]
  have h0 := (center_eq h h one_pos L h1).1
  have hL' : ∀ z, e z = L z := fun z => by rw [hL z, h0, zero_add]
  obtain ⟨z₀, h₀⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨m1, m2⟩ := h.mem z₀ h₀
  have h2 : (L z₀) ^ n = t := by
    refine hout _ ?_ (by rw [L.norm_map, m2])
    rw [← hL', ← he]; exact Set.mem_image_of_mem _ m1
  obtain ⟨g, hg⟩ := exists_dihedral h.ne_zero ht h₀ h2
  exact ⟨g, IsometryEquiv.ext fun z => (hg z).trans (hL' z).symm⟩

/-! ### The hypocycloids -/

lemma norm_mode {ν : ℕ} (hν : 3 ≤ ν) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖laurent ν z‖ ≤ 1 ∧ (‖laurent ν z‖ = 1 → laurent ν z ^ ν = 1) := by
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  have hν1 : (0 : ℝ) < ν - 1 := by
    have : (3 : ℝ) ≤ ν := by exact_mod_cast hν
    linarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  set u : ℂ := z ^ (1 - ν : ℤ) with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_zpow, hz, one_zpow]
  have e1 : ‖laurent ν z‖ = ‖(ν - 1 : ℝ) • z + u‖ / ν := by
    rw [laurent, norm_div, Complex.norm_natCast]
    congr 2
    rw [Complex.real_smul]; push_cast; ring
  have hsm : ‖(ν - 1 : ℝ) • z‖ = ν - 1 := by rw [norm_smul, hz, mul_one, Real.norm_of_nonneg hν1.le]
  constructor
  · rw [e1, div_le_one hν0]
    calc _ ≤ ‖(ν - 1 : ℝ) • z‖ + ‖u‖ := norm_add_le _ _
      _ = ν := by rw [hsm, hu1]; ring
  · intro h
    rw [e1, div_eq_one_iff_eq hν0.ne'] at h
    have h1 : SameRay ℝ ((ν - 1 : ℝ) • z) u := by
      rw [sameRay_iff_norm_add, h, hsm, hu1]; ring
    have h2 : u = z := by
      have h3 := h1.norm_smul_eq
      rw [hsm, hu1, one_smul] at h3
      exact (smul_right_injective ℂ hν1.ne' h3)
    have h3 : laurent ν z = z := by
      have : (ν : ℂ) ≠ 0 := by exact_mod_cast hν0.ne'
      rw [laurent, ← hu, h2]; field_simp; ring
    have h4 : z ^ ν = 1 := by
      have h5 : z * z ^ (-(ν : ℤ)) = z * 1 := by
        rw [mul_one]
        conv_rhs => rw [← h2, hu]
        rw [sub_eq_add_neg, zpow_add₀ hz0, zpow_one]
      have h6 := mul_left_cancel₀ hz0 h5
      rwa [zpow_neg, inv_eq_one, zpow_natCast] at h6
    rw [h3, h4]

lemma laurent_root {ν : ℕ} (hν : 3 ≤ ν) {z : ℂ} (hz : z ^ ν = 1) : laurent ν z = z := by
  have h0 : (ν : ℂ) ≠ 0 := by exact_mod_cast (by omega : ν ≠ 0)
  have hz0 : z ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hz; exact zero_ne_one hz
  rw [laurent, sub_eq_add_neg (1 : ℤ), zpow_add₀ hz0, zpow_one, zpow_neg, zpow_natCast, hz]
  field_simp; ring

lemma norm_root {ν : ℕ} (hν : 3 ≤ ν) {z : ℂ} (hz : z ^ ν = 1) : ‖z‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one hz (by omega)

/-- The outermost points of the hypocycloid are its cusps, the `ν`-th roots of unity. -/
lemma hypocycloid_round {ν : ℕ} (hν : 3 ≤ ν) : IsRound (hypocycloid ν) 1 ν 1 := by
  rw [← laurent_image (by omega)]
  refine ⟨by omega, one_ne_zero, ?_, fun z hz => ⟨⟨z, ?_, laurent_root hν hz⟩, norm_root hν hz⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (norm_mode hν (mem_sphere_zero_iff_norm.1 hz)).1
  · exact mem_sphere_zero_iff_norm.2 (norm_root hν hz)

lemma hypocycloid_outer {ν : ℕ} (hν : 3 ≤ ν) : ∀ z ∈ hypocycloid ν, ‖z‖ = 1 → z ^ ν = 1 := by
  rw [← laurent_image (by omega)]
  rintro _ ⟨z, hz, rfl⟩
  exact (norm_mode hν (mem_sphere_zero_iff_norm.1 hz)).2

/-- **Proposition 7.1**, the symmetry group of the regular hypocycloid with `ν ≥ 3` cusps is the
dihedral group `D_ν`. -/
theorem hypocycloid_symmetryGroup {ν : ℕ} [NeZero ν] (hν : 3 ≤ ν) :
    symmetryGroup (hypocycloid ν) = (dihedralHom ν).range := by
  refine symmetryGroup_eq (hypocycloid_round hν) (map_one _) (hypocycloid_outer hν) ?_ ?_
  · rw [← laurent_image (by omega)]
    rintro a ha _ ⟨z, hz, rfl⟩
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at ha; exact zero_ne_one ha
    refine ⟨a * z, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_mul, norm_root hν ha, hz, one_mul]
    · have : a ^ (1 - ν : ℤ) = a := by
        rw [sub_eq_add_neg, zpow_add₀ ha0, zpow_one, zpow_neg, zpow_natCast, ha, inv_one, mul_one]
      rw [laurent, laurent, mul_zpow, this]; ring
  · rw [← laurent_image (by omega)]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(starRingEnd ℂ) z, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [RCLike.norm_conj, hz]
    · simp only [laurent, map_div₀, map_add, map_mul, map_sub, map_natCast, map_one, map_zpow₀]

/-! ### The Lamé curves -/

lemma fourth_root {a : ℂ} (ha : a ^ 4 = 1) : a = 1 ∨ a = -1 ∨ a = I ∨ a = -I := by
  have h1 : (a - 1) * (a + 1) * ((a - I) * (a + I)) = 0 := by
    linear_combination ha - (a ^ 2 - 1) * I_sq
  rcases mul_eq_zero.1 h1 with h | h <;> rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
  · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.1 h)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h)))

lemma lame_rot {r : ℝ} {a z : ℂ} (ha : a ^ 4 = 1) (hz : z ∈ lameCurve r) : a * z ∈ lameCurve r := by
  have hz : |z.re| ^ r + |z.im| ^ r = 1 := hz
  change |(a * z).re| ^ r + |(a * z).im| ^ r = 1
  rcases fourth_root ha with rfl | rfl | rfl | rfl <;> simp <;> linarith

lemma lame_conj {r : ℝ} {z : ℂ} (hz : z ∈ lameCurve r) : (starRingEnd ℂ) z ∈ lameCurve r := by
  have hz : |z.re| ^ r + |z.im| ^ r = 1 := hz
  change |((starRingEnd ℂ) z).re| ^ r + |((starRingEnd ℂ) z).im| ^ r = 1
  simpa using hz

/-- With `a = |x|^r`, `b = |y|^r`, a point of the curve has `a + b = 1` and
`|z|² = a^(2/r) + b^(2/r)`. -/
lemma lame_norm_sq {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖z‖ ^ 2 = (|z.re| ^ r) ^ (2 / r) + (|z.im| ^ r) ^ (2 / r) := by
  have e : ∀ x : ℝ, (|x| ^ r) ^ (2 / r) = x ^ 2 := fun x => by
    rw [← Real.rpow_mul (abs_nonneg x), mul_div_cancel₀ _ hr.ne', Real.rpow_two, sq_abs]
  rw [e, e, Complex.sq_norm, Complex.normSq_apply]; ring

/-- The extreme distances from `0` on a Lamé curve, squared: `1` and `2^(1 - 2/r)`. -/
noncomputable def diagSq (r : ℝ) : ℝ := 2 ^ (1 - 2 / r)

lemma diagSq_pos (r : ℝ) : 0 < diagSq r := Real.rpow_pos_of_pos two_pos _

lemma half_rpow {s : ℝ} : ((1 : ℝ) / 2) ^ s + (1 / 2) ^ s = 2 ^ (1 - s) := by
  rw [Real.rpow_sub two_pos, Real.rpow_one, Real.div_rpow one_pos.le two_pos.le, Real.one_rpow]
  ring

/-- A point with `|x|^r = |y|^r = 1/2`, on the diagonal. -/
lemma exists_diag {r : ℝ} (hr : 0 < r) : ∃ z ∈ lameCurve r, ‖z‖ ^ 2 = diagSq r := by
  have h0 : (0 : ℝ) < (1 / 2) ^ (1 / r) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : |(1 / 2 : ℝ) ^ (1 / r)| ^ r = 1 / 2 := by
    rw [abs_of_pos h0, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hr.ne', Real.rpow_one]
  refine ⟨⟨(1 / 2) ^ (1 / r), (1 / 2) ^ (1 / r)⟩, ?_, ?_⟩
  · change |(1 / 2 : ℝ) ^ (1 / r)| ^ r + |(1 / 2 : ℝ) ^ (1 / r)| ^ r = 1
    rw [h1]; norm_num
  · rw [lame_norm_sq hr]
    simp only
    rw [h1, half_rpow, diagSq]

lemma one_mem_lame {r : ℝ} (hr : 0 < r) : (1 : ℂ) ∈ lameCurve r := by
  change |(1 : ℂ).re| ^ r + |(1 : ℂ).im| ^ r = 1
  simp [Real.zero_rpow hr.ne']

section small

variable {r : ℝ} (hr : 0 < r) (hr2 : r < 2)
include hr hr2

lemma one_lt_two_div : 1 < 2 / r := by rw [lt_div_iff₀ hr]; linarith

lemma lame_small_bounds {z : ℂ} (hz : z ∈ lameCurve r) :
    diagSq r ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1 := by
  have hz : |z.re| ^ r + |z.im| ^ r = 1 := hz
  have ha := Real.rpow_nonneg (abs_nonneg z.re) r
  have hb := Real.rpow_nonneg (abs_nonneg z.im) r
  have hs := one_lt_two_div hr hr2
  rw [lame_norm_sq hr]
  constructor
  · have h : (|z.re| ^ r + |z.im| ^ r) ^ (2 / r) ≤
        2 ^ (2 / r - 1) * ((|z.re| ^ r) ^ (2 / r) + (|z.im| ^ r) ^ (2 / r)) := by
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨_, ha⟩ ⟨_, hb⟩ hs.le
    rw [hz, Real.one_rpow] at h
    have e : diagSq r * 2 ^ (2 / r - 1) = 1 := by
      rw [diagSq, ← Real.rpow_add two_pos]; norm_num
    have h2 : (0 : ℝ) < 2 ^ (2 / r - 1) := Real.rpow_pos_of_pos two_pos _
    rw [← mul_le_mul_iff_left₀ h2, e]; linarith
  · have h1 := Real.rpow_le_rpow_of_exponent_ge' ha (by linarith) zero_le_one hs.le
    have h2 := Real.rpow_le_rpow_of_exponent_ge' hb (by linarith) zero_le_one hs.le
    rw [Real.rpow_one] at h1 h2
    linarith

lemma lame_small_round : IsRound (lameCurve r) 1 4 1 := by
  refine ⟨by norm_num, one_ne_zero, fun z hz => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · have := (lame_small_bounds hr hr2 hz).2
    exact (sq_le_one_iff₀ (norm_nonneg z)).1 this
  · simpa using lame_rot hz (one_mem_lame hr)
  · exact Complex.norm_eq_one_of_pow_eq_one hz (by norm_num)

lemma lame_small_outer : ∀ z ∈ lameCurve r, ‖z‖ = 1 → z ^ 4 = 1 := by
  intro z hz h
  have hz : |z.re| ^ r + |z.im| ^ r = 1 := hz
  have ha := Real.rpow_nonneg (abs_nonneg z.re) r
  have hb := Real.rpow_nonneg (abs_nonneg z.im) r
  have hs := one_lt_two_div hr hr2
  have h1 : (|z.re| ^ r) ^ (2 / r) + (|z.im| ^ r) ^ (2 / r) = 1 := by
    rw [← lame_norm_sq hr, h, one_pow]
  have h2 : z.re = 0 ∨ z.im = 0 := by
    by_contra hne
    push Not at hne
    have ha' : 0 < |z.re| ^ r := Real.rpow_pos_of_pos (abs_pos.2 hne.1) r
    have hb' : 0 < |z.im| ^ r := Real.rpow_pos_of_pos (abs_pos.2 hne.2) r
    have h3 := Real.rpow_lt_rpow_of_exponent_gt ha' (by linarith) hs
    have h4 := Real.rpow_lt_rpow_of_exponent_gt hb' (by linarith) hs
    rw [Real.rpow_one] at h3 h4
    linarith
  have h5 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h6 : ‖z‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h6; linarith
  rcases h2 with h2 | h2
  · have e : z = z.im * I := Complex.ext (by simp [h2]) (by simp)
    rw [h2] at h5
    have : (z.im : ℂ) ^ 2 = 1 := by exact_mod_cast (by linarith : z.im ^ 2 = 1)
    rw [e, mul_pow, I_pow_four, mul_one, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, this, one_pow]
  · have e : z = z.re := Complex.ext (by simp) (by simp [h2])
    rw [h2] at h5
    have : (z.re : ℂ) ^ 2 = 1 := by exact_mod_cast (by linarith : z.re ^ 2 = 1)
    rw [e, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, this, one_pow]

end small

section large

variable {r : ℝ} (hr2 : 2 < r)
include hr2

lemma two_div_lt_one : 0 < 2 / r ∧ 2 / r < 1 :=
  ⟨by positivity, by rw [div_lt_one (by linarith)]; exact hr2⟩

lemma one_lt_diagSq : 1 < diagSq r :=
  Real.one_lt_rpow one_lt_two (by linarith [(two_div_lt_one hr2).2])

lemma lame_large_bounds {z : ℂ} (hz : z ∈ lameCurve r) :
    1 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ diagSq r ∧ (‖z‖ ^ 2 = diagSq r → z.re ^ 2 = z.im ^ 2) := by
  have hr : 0 < r := by linarith
  have hz : |z.re| ^ r + |z.im| ^ r = 1 := hz
  have ha := Real.rpow_nonneg (abs_nonneg z.re) r
  have hb := Real.rpow_nonneg (abs_nonneg z.im) r
  obtain ⟨hs0, hs⟩ := two_div_lt_one hr2
  rw [lame_norm_sq hr]
  refine ⟨?_, ?_⟩
  · have h1 := Real.rpow_le_rpow_of_exponent_ge' ha (by linarith) hs0.le hs.le
    have h2 := Real.rpow_le_rpow_of_exponent_ge' hb (by linarith) hs0.le hs.le
    rw [Real.rpow_one] at h1 h2
    linarith
  · have e : ((1 : ℝ) / 2) ^ (2 / r) = diagSq r / 2 := by
      rw [diagSq, ← half_rpow]; ring
    by_cases hab : |z.re| ^ r = |z.im| ^ r
    · have h1 : |z.re| ^ r = 1 / 2 := by linarith
      have h2 : |z.im| ^ r = 1 / 2 := by linarith
      refine ⟨by rw [h1, h2, e]; linarith, fun _ => ?_⟩
      have h3 := (Real.rpow_left_inj (abs_nonneg _) (abs_nonneg _) hr.ne').1 hab
      rw [← sq_abs, h3, sq_abs]
    · have h := (Real.strictConcaveOn_rpow hs0 hs).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) hab
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h
      rw [← mul_add, ← mul_add, hz, mul_one, e] at h
      exact ⟨by linarith, fun h' => absurd h' (by linarith)⟩

lemma lame_large_round :
    IsRound (lameCurve r) (√(diagSq r)) 4 ((-(diagSq r) ^ 2 : ℝ) : ℂ) := by
  have hr : 0 < r := by linarith
  have hD := diagSq_pos r
  refine ⟨by norm_num, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have : -(diagSq r) ^ 2 ≠ 0 := by simpa using hD.ne'
    exact_mod_cast this
  · exact Real.le_sqrt_of_sq_le (lame_large_bounds hr2 hz).2.1
  · have h1 : ‖z‖ ^ 2 = diagSq r := by
      have h2 := congrArg norm hz
      rw [norm_pow, Complex.norm_real, norm_neg, Real.norm_of_nonneg (sq_nonneg _),
        show (4 : ℕ) = 2 * 2 from rfl, pow_mul] at h2
      exact (sq_eq_sq₀ (sq_nonneg _) hD.le).1 h2
    have h3 : (z ^ 2 - (diagSq r : ℂ) * I) * (z ^ 2 + (diagSq r : ℂ) * I) = 0 := by
      push_cast at hz
      linear_combination hz - (diagSq r : ℂ) ^ 2 * I_sq
    have h4 : (z ^ 2).re = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · rw [sub_eq_zero.1 h]; simp
      · rw [eq_neg_of_add_eq_zero_left h]; simp
    have h5 : z.re ^ 2 = z.im ^ 2 := by
      rw [sq, Complex.mul_re] at h4; linarith
    have h6 : z.re ^ 2 = 1 / 2 * 2 ^ (1 - 2 / r) := by
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      rw [← diagSq]; linarith
    have h7 : ∀ x : ℝ, x ^ 2 = 1 / 2 * 2 ^ (1 - 2 / r) → |x| ^ r = 1 / 2 := by
      intro x hx
      have e1 : |x| ^ r = (x ^ 2) ^ (r / 2) := by
        rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
      have e2 : (1 / 2 : ℝ) * 2 ^ (1 - 2 / r) = 2 ^ (-(2 / r)) := by
        rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_neg two_pos.le]; field_simp
      rw [e1, hx, e2, ← Real.rpow_mul two_pos.le]
      have e3 : -(2 / r) * (r / 2) = -1 := by field_simp
      rw [e3, Real.rpow_neg_one]; norm_num
    refine ⟨?_, ?_⟩
    · change |z.re| ^ r + |z.im| ^ r = 1
      rw [h7 _ h6, h7 _ (h5 ▸ h6)]; norm_num
    · rw [← h1, Real.sqrt_sq (norm_nonneg _)]

lemma lame_large_outer :
    ∀ z ∈ lameCurve r, ‖z‖ = √(diagSq r) → z ^ 4 = ((-(diagSq r) ^ 2 : ℝ) : ℂ) := by
  intro z hz h
  have h1 : ‖z‖ ^ 2 = diagSq r := by rw [h, Real.sq_sqrt (diagSq_pos r).le]
  have h2 := (lame_large_bounds hr2 hz).2.2 h1
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  have h3 : diagSq r = 2 * z.re ^ 2 := by linarith
  have h4 : z ^ 4 = (((z.re ^ 2 - z.im ^ 2) ^ 2 - 4 * (z.re ^ 2 * z.im ^ 2) : ℝ) : ℂ) +
      ((4 * (z.re * z.im) * (z.re ^ 2 - z.im ^ 2) : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    linear_combination (4 * (z.re : ℂ) * z.im ^ 3 * I + z.im ^ 4 * (I ^ 2 - 1) +
      6 * (z.re : ℂ) ^ 2 * z.im ^ 2) * I_sq
  rw [h4, h3, ← h2]
  push_cast; ring

end large

/-- **Proposition 7.1**, the symmetry group of the Lamé curve `|x|^r + |y|^r = 1`, `r > 0`,
`r ≠ 2`, is the dihedral group `D₄`. -/
theorem lame_symmetryGroup {r : ℝ} (hr : 0 < r) (hr2 : r ≠ 2) :
    symmetryGroup (lameCurve r) = (dihedralHom 4).range := by
  rcases lt_or_gt_of_ne hr2 with h | h
  · exact symmetryGroup_eq (lame_small_round hr h) (map_one _) (lame_small_outer hr h)
      (fun a ha z hz => lame_rot ha hz) fun z hz => lame_conj hz
  · exact symmetryGroup_eq (lame_large_round h) (Complex.conj_ofReal _) (lame_large_outer h)
      (fun a ha z hz => lame_rot ha hz) fun z hz => lame_conj hz

/-- For `r = 2` the curve is the unit circle, and all rotations about `0` are symmetries. -/
theorem circle_symmetry (a : Circle) :
    lameCurve 2 = Metric.sphere 0 1 ∧
      (rotation a).toIsometryEquiv ∈ symmetryGroup (lameCurve 2) := by
  have e : lameCurve 2 = Metric.sphere 0 1 := by
    ext z
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) one_pos.le, Complex.sq_norm,
      Complex.normSq_apply]
    change |z.re| ^ (2 : ℝ) + |z.im| ^ (2 : ℝ) = 1 ↔ _
    rw [Real.rpow_two, Real.rpow_two, sq_abs, sq_abs, sq, sq, one_pow]
  refine ⟨e, ?_⟩
  change (rotation a) '' lameCurve 2 = lameCurve 2
  rw [e, LinearIsometryEquiv.image_sphere, map_zero]

/-! ### Proposition 7.1 -/

/-- Two plane sets are similar if an isometry followed by a scaling by `c > 0` maps one onto the
other. -/
def Similar (S T : Set ℂ) : Prop :=
  ∃ (e : ℂ ≃ᵢ ℂ) (c : ℝ), 0 < c ∧ S = (fun z => (c : ℂ) * e z) '' T

lemma astroid_inner : ∃ z ∈ astroid, ‖z‖ ^ 2 = 1 / 4 := by
  obtain ⟨z, hz, h⟩ := exists_diag (r := 2 / 3) (by norm_num)
  refine ⟨z, hz, ?_⟩
  rw [h, diagSq, show (1 : ℝ) - 2 / (2 / 3) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  norm_num

lemma astroid_inner_le {z : ℂ} (hz : z ∈ astroid) : 1 / 4 ≤ ‖z‖ ^ 2 := by
  have h := (lame_small_bounds (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num) hz).1
  rw [diagSq, show (1 : ℝ) - 2 / (2 / 3) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at h
  norm_num at h ⊢
  exact h

/-- **Proposition 7.1**, uniqueness. If the Lamé curve `|x|^r + |y|^r = 1`, `r > 0`, is similar to
the regular hypocycloid with `ν ≥ 3` cusps, then `r = 2/3` and `ν = 4`: the common member is the
astroid. -/
theorem unique_common {r : ℝ} (hr : 0 < r) {ν : ℕ} (hν : 3 ≤ ν)
    (h : Similar (lameCurve r) (hypocycloid ν)) : r = 2 / 3 ∧ ν = 4 := by
  obtain ⟨e, c, hc, h⟩ := h
  obtain ⟨L, hL⟩ := isometry_affine e
  have h' : lameCurve r = (fun z => (c : ℂ) * e 0 + (c : ℂ) * L z) '' hypocycloid ν := by
    rw [h]; exact Set.image_congr fun z _ => by rw [hL z]; ring
  have hH := hypocycloid_round hν
  -- the similarity fixes `0`, and the outermost points correspond
  have key : ∀ {M : ℝ} {t : ℂ}, IsRound (lameCurve r) M 4 t →
      M = c ∧ lameCurve r = (fun z => (c : ℂ) * L z) '' hypocycloid ν := by
    intro M t hR
    obtain ⟨h1, h2⟩ := center_eq hR hH hc L h'
    refine ⟨by rw [h2, mul_one], ?_⟩
    rw [h']; exact Set.image_congr fun z _ => by rw [h1, zero_add]
  have hnorm : ∀ z, ‖(c : ℂ) * L z‖ = c * ‖z‖ := fun z => by
    rw [norm_mul, L.norm_map, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have count : ∀ {M : ℝ} {t : ℂ}, IsRound (lameCurve r) M 4 t →
      (∀ z ∈ lameCurve r, ‖z‖ = M → z ^ 4 = t) → ν = 4 := by
    intro M t hR hout
    obtain ⟨h1, h2⟩ := key hR
    have e : {z : ℂ | z ^ 4 = t} = (fun z => (c : ℂ) * L z) '' {z | z ^ ν = 1} := by
      ext w
      constructor
      · intro hw
        obtain ⟨m1, m2⟩ := hR.mem w hw
        rw [h2] at m1
        obtain ⟨z, hz, rfl⟩ := m1
        rw [hnorm, h1] at m2
        exact ⟨z, hypocycloid_outer hν z hz (mul_left_cancel₀ hc.ne' (m2.trans (mul_one c).symm)),
          rfl⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨m1, m2⟩ := hH.mem z hz
        refine hout _ (by rw [h2]; exact Set.mem_image_of_mem _ m1) ?_
        rw [hnorm, m2, mul_one, h1]
    have hinj : Function.Injective fun z => (c : ℂ) * L z := fun a b hab =>
      L.injective (mul_left_cancel₀ (by exact_mod_cast hc.ne') hab)
    have h3 := congrArg Set.ncard e
    rw [Set.ncard_image_of_injective _ hinj, ncard_pow_eq (by norm_num) hR.ne_zero,
      ncard_pow_eq (by omega) one_ne_zero] at h3
    exact h3.symm
  -- the innermost points correspond
  have inner : ∀ {M : ℝ} {t : ℂ}, IsRound (lameCurve r) M 4 t → ν = 4 →
      (∃ w ∈ lameCurve r, ‖w‖ ^ 2 = c ^ 2 / 4) ∧ ∀ w ∈ lameCurve r, c ^ 2 / 4 ≤ ‖w‖ ^ 2 := by
    intro M t hR hν4
    obtain ⟨h1, h2⟩ := key hR
    subst hν4
    rw [← astroid_eq_hypocycloid] at h2
    constructor
    · obtain ⟨z, hz, hz'⟩ := astroid_inner
      refine ⟨(c : ℂ) * L z, by rw [h2]; exact Set.mem_image_of_mem _ hz, ?_⟩
      rw [hnorm, mul_pow, hz']; ring
    · intro w hw
      rw [h2] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      have h3 := mul_le_mul_of_nonneg_left (astroid_inner_le hz) (sq_nonneg c)
      rw [hnorm, mul_pow]; linarith
  rcases lt_trichotomy r 2 with h2 | h2 | h2
  · have hR := lame_small_round hr h2
    have hν4 := count hR (lame_small_outer hr h2)
    refine ⟨?_, hν4⟩
    have hc1 : (1 : ℝ) = c := (key hR).1
    obtain ⟨⟨w, hw, hw'⟩, hle⟩ := inner hR hν4
    obtain ⟨w₂, hw₂, hw₂'⟩ := exists_diag hr
    have h3 : diagSq r = 1 / 4 := by
      apply le_antisymm
      · have := (lame_small_bounds hr h2 hw).1
        rw [hw', ← hc1] at this; linarith
      · have := hle w₂ hw₂
        rw [hw₂', ← hc1] at this; linarith
    rw [diagSq, show (1 : ℝ) / 4 = 2 ^ (-2 : ℝ) by
      rw [Real.rpow_neg two_pos.le, Real.rpow_two]; norm_num] at h3
    have h4 := (Real.rpow_right_inj two_pos (by norm_num)).1 h3
    field_simp at h4 ⊢
    linarith
  · exfalso
    subst h2
    have hS := (circle_symmetry 1).1
    have hR : IsRound (lameCurve 2) 1 4 1 := by
      rw [hS]
      exact ⟨by norm_num, one_ne_zero, fun z hz => (mem_sphere_zero_iff_norm.1 hz).le,
        fun z hz => ⟨mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one hz
          (by norm_num)), Complex.norm_eq_one_of_pow_eq_one hz (by norm_num)⟩⟩
    obtain ⟨h1, h2⟩ := key hR
    obtain ⟨z₀, h₀⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by omega : 0 < ν)
    have hz₀ : ‖z₀‖ = 1 := by
      have := congrArg norm h₀
      rw [norm_pow, norm_neg, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
    have m1 : laurent ν z₀ ∈ hypocycloid ν := by
      rw [← laurent_image (by omega)]
      exact Set.mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz₀)
    have m2 : (c : ℂ) * L (laurent ν z₀) ∈ lameCurve 2 := by
      rw [h2]; exact Set.mem_image_of_mem _ m1
    rw [hS, mem_sphere_zero_iff_norm, hnorm, ← h1, one_mul] at m2
    have hz0 : z₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hz₀]; exact one_ne_zero)
    have hν0 : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
    have e1 : laurent ν z₀ = ((ν - 2 : ℝ) / ν : ℝ) * z₀ := by
      rw [laurent, sub_eq_add_neg (1 : ℤ), zpow_add₀ hz0, zpow_one, zpow_neg, zpow_natCast, h₀]
      push_cast; field_simp; ring
    have hν3 : (3 : ℝ) ≤ ν := by exact_mod_cast hν
    rw [e1, norm_mul, hz₀, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (by linarith) hν0.le), div_eq_one_iff_eq hν0.ne'] at m2
    linarith
  · exfalso
    have hR := lame_large_round h2
    have hν4 := count hR (lame_large_outer h2)
    have hc1 : √(diagSq r) = c := (key hR).1
    have hc2 : c ^ 2 = diagSq r := by rw [← hc1, Real.sq_sqrt (diagSq_pos r).le]
    obtain ⟨w, hw, hw'⟩ := (inner hR hν4).1
    have h3 := (lame_large_bounds h2 hw).1
    have h4 : diagSq r < 2 := by
      have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (by linarith [(two_div_lt_one h2).1] : 1 - 2 / r < 1)
      rwa [Real.rpow_one] at this
    rw [hw', hc2] at h3
    linarith

/-- **Proposition 7.1** as an equivalence: a Lamé curve and a regular hypocycloid are similar
exactly when both are the astroid. -/
theorem similar_iff {r : ℝ} (hr : 0 < r) {ν : ℕ} (hν : 3 ≤ ν) :
    Similar (lameCurve r) (hypocycloid ν) ↔ r = 2 / 3 ∧ ν = 4 := by
  refine ⟨unique_common hr hν, ?_⟩
  rintro ⟨rfl, rfl⟩
  refine ⟨1, 1, one_pos, ?_⟩
  have : (fun z : ℂ => ((1 : ℝ) : ℂ) * (1 : ℂ ≃ᵢ ℂ) z) = id := by ext z; simp
  rw [this, Set.image_id]
  exact astroid_eq_hypocycloid

/-- The Lamé curve `|x|^r + |y|^r = 1` with a negative index. The points with `x = 0` or `y = 0` do
not belong to it; they are excluded because `0 ^ r = 0` in Mathlib. -/
def lameCurveNeg (r : ℝ) : Set ℂ := {z | z ∈ lameCurve r ∧ z.re ≠ 0 ∧ z.im ≠ 0}

/-- For a negative index the curve `|x|^r + |y|^r = 1`, `x, y ≠ 0`, is unbounded, so it is not
similar to a hypocycloid either. -/
theorem not_similar_of_neg {r : ℝ} (hr : r < 0) {ν : ℕ} (hν : 3 ≤ ν) :
    ¬ Similar (lameCurveNeg r) (hypocycloid ν) := by
  rintro ⟨e, c, hc, h⟩
  obtain ⟨L, hL⟩ := isometry_affine e
  set y : ℝ := c * (‖e 0‖ + 1) + 1 with hy
  have hy1 : 1 < y := by
    have : 0 < c * (‖e 0‖ + 1) := by positivity
    linarith
  have hy0 : 0 < y := by linarith
  have ht : y ^ r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hy1 hr
  have hx0 : 0 < (1 - y ^ r) ^ (1 / r) := Real.rpow_pos_of_pos (by linarith) _
  have hw : (⟨(1 - y ^ r) ^ (1 / r), y⟩ : ℂ) ∈ lameCurveNeg r := by
    refine ⟨?_, hx0.ne', hy0.ne'⟩
    change |(1 - y ^ r) ^ (1 / r)| ^ r + |y| ^ r = 1
    rw [abs_of_pos hx0, abs_of_pos hy0, ← Real.rpow_mul (by linarith),
      one_div_mul_cancel hr.ne, Real.rpow_one]
    ring
  rw [h] at hw
  obtain ⟨z, hz, hz'⟩ := hw
  have h1 : ‖(c : ℂ) * e z‖ ≤ c * (‖e 0‖ + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hL z]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hc.le
    rw [L.norm_map]
    linarith [(hypocycloid_round hν).le z hz]
  have h2 := Complex.abs_im_le_norm ((c : ℂ) * e z)
  have h3 : ((c : ℂ) * e z).im = y := congrArg Complex.im hz'
  rw [h3, abs_of_pos hy0] at h2
  linarith

end AstroidTower
