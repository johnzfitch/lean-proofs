/-
"Rotation Maps and Copying", the paragraph "Integer positions" after Theorem 3.4, and the remark on
Hadamard decays before it.

At integer positions a relative map may be any power sequence of a stabilizer element. Two of them
escape the single-offset sums. (1) The cyclic permutation of the `d` coordinates for the Hadamard
form, exactly when `d ≥ 3`. (2) For the determinant, `A^n` on the queries and `(-1)^n A^n` on both
keys, where `A` is a chunk rotation, exactly when the angle of `A` is not a multiple of `π` on some
chunk. The paper states both conditions as sufficient. The 3-form under its torus escapes
at integer positions exactly when some chunk has no rate `≡ 0 (mod 2π)`, and the rates of the
language model are of this kind. The criterion for one term is `phase_singleOffset_int_iff`.
-/
import RotationsNotOrientation.Separable
import RotationsNotOrientation.Hadamard

namespace RotationsNotOrientation

open Matrix

/-- Position maps with `A_{m+n} = A_m A_n` that stabilize `T` at every integer are relative at
integer positions. -/
lemma relativeInt_of_stab {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : Tri V}
    {A B C : ℤ → V →L[ℝ] V} (hA : ∀ m n, A (m + n) = A m * A n)
    (hB : ∀ m n, B (m + n) = B m * B n) (hC : ∀ m n, C (m + n) = C m * C n)
    (h : ∀ n, (A n, B n, C n) ∈ Stab T) : IsRelativeInt T A B C := by
  intro q k k' i j l i' j' l' h1 h2
  have e : ∀ s i j l : ℤ, T (A (s + i) q) (B (s + j) k) (C (s + l) k') =
      T (A i q) (B j k) (C l k') := fun s i j l => by
    rw [hA, hB, hC]; exact h s _ _ _
  rw [← e (i' - i) i j l]
  congr 3 <;> [congr 2; congr 1; congr 1] <;> omega

/-! ### The cyclic permutation and the Hadamard form -/

section Cyclic

variable (d : ℕ) [NeZero d]

/-- The `n`-th power of the cyclic permutation of the coordinates, `(A_n x)_h = x_{h+n}` with
indices modulo `d`. -/
noncomputable def cyc (n : ℤ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (LinearMap.funLeft ℝ ℝ fun h : Fin d => h + n • (1 : Fin d))

variable {d}

@[simp] lemma cyc_apply (n : ℤ) (x : Fin d → ℝ) (h : Fin d) :
    cyc d n x h = x (h + n • (1 : Fin d)) := rfl

lemma cyc_zero : cyc d 0 = 1 := by ext x h; simp

lemma cyc_add (m n : ℤ) : cyc d (m + n) = cyc d m * cyc d n := by
  ext x h
  rw [cyc_apply, mul_apply_eq_comp, cyc_apply, cyc_apply, add_smul, add_assoc]

/-- The cyclic permutation is bounded: it preserves the norm. -/
theorem cyc_norm (n : ℤ) (x : Fin d → ℝ) : ‖cyc d n x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun h => norm_le_pi_norm x _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun h => ?_)
  have := norm_le_pi_norm (cyc d n x) (h - n • (1 : Fin d))
  rwa [cyc_apply, sub_add_cancel] at this

/-- "Integer positions": the cyclic permutation of the coordinates, applied to all three slots, is
relative for the Hadamard form at integer positions. -/
theorem cyc_relative : IsRelativeInt (hadForm d) (cyc d) (cyc d) (cyc d) :=
  relativeInt_of_stab cyc_add cyc_add cyc_add fun n u v w => by
    simp only [hadForm_apply, had, cyc_apply]
    exact Equiv.sum_comp (Equiv.addRight (n • (1 : Fin d))) fun h => u h * v h * w h

/-- "Integer positions": for width `d ≥ 3` the score of the cyclic permutation is not a sum of
single-offset functions, for generic inputs. -/
theorem cyc_generic (hd : 3 ≤ d) : ForGenericInputs fun q k k' =>
    ¬ ScoreSingleOffset (hadForm d) (cyc d) (cyc d) (cyc d) q k k' := by
  simp only [scoreSingleOffset_iff cyc_zero cyc_relative]
  refine generic_of_ne (1 : ℤ) 0 0 (u := Pi.single 0 1) (v := Pi.single 0 1)
    (w := Pi.single 0 1) ?_
  have h1 : ((1 : ℤ) • (1 : Fin d)) ≠ 0 := by
    rw [one_smul, Ne, Fin.ext_iff, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)]
    norm_num
  have h2 : (((1 : ℤ) + 1) • (1 : Fin d)) ≠ 0 := by
    rw [add_smul, one_smul, Ne, Fin.ext_iff, Fin.val_add, Fin.val_one', Fin.val_zero,
      Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt (by omega)]
    norm_num
  have h3 : ∀ x y : ℤ, hadForm d (Pi.single 0 1) (cyc d x (Pi.single 0 1))
      (cyc d y (Pi.single 0 1)) =
      (if x • (1 : Fin d) = 0 then 1 else 0) * (if y • (1 : Fin d) = 0 then 1 else 0) := by
    intro x y
    rw [hadForm_apply, had, Finset.sum_eq_single 0]
    · simp [Pi.single_apply]
    · intro j _ hj; simp [hj]
    · simp
  simp only [tripleDiff, h3, zero_add, zero_smul, ite_eq_right h1, ite_eq_right h2]
  norm_num

/-- For `d ≤ 2` the score of the cyclic permutation is a sum of single-offset functions, so the
condition `d ≥ 3` is needed. -/
theorem cyc_singleOffset_iff :
    (∀ q k k', ScoreSingleOffset (hadForm d) (cyc d) (cyc d) (cyc d) q k k') ↔ d ≤ 2 := by
  constructor
  · intro h
    by_contra hd
    exact (cyc_generic (d := d) (by omega)).not_forall h
  · intro hd q k k'
    rw [scoreSingleOffset_iff cyc_zero cyc_relative]
    simp only [hadForm_apply, had, cyc_apply]
    refine SingleOffset.sum _ fun h _ => ?_
    have hd' : d = 1 ∨ d = 2 := by have := NeZero.pos d; omega
    rcases hd' with rfl | rfl
    · refine ⟨fun _ => q h * k h * k' h, 0, 0, fun x y => ?_⟩
      have e : ∀ j : Fin 1, j = h := fun j => Subsingleton.elim j h
      simp only [e (h + x • 1), e (h + y • 1)]; simp
    · -- split `k`, `k'` into the parts of period one and alternating sign
      let s : Fin 2 → ℝ := ![1, -1]
      have hs : ∀ a b : Fin 2, s a * s b = s (a - b) := by
        intro a b; fin_cases a <;> fin_cases b <;> simp [s]
      have hk : ∀ (k : Fin 2 → ℝ) (h a : Fin 2),
          k (h + a) = (k 0 + k 1) / 2 + (k h - k (h + 1)) / 2 * s a := by
        intro k h a
        fin_cases h <;> fin_cases a <;> simp [s] <;> ring
      refine ⟨fun x => q h * ((k 0 + k 1) / 2 * ((k' 0 + k' 1) / 2) +
          (k h - k (h + 1)) / 2 * ((k' 0 + k' 1) / 2) * s (x • 1)),
        fun y => q h * ((k 0 + k 1) / 2 * ((k' h - k' (h + 1)) / 2) * s (y • 1)),
        fun z => q h * ((k h - k (h + 1)) / 2 * ((k' h - k' (h + 1)) / 2) * s (z • 1)),
        fun x y => ?_⟩
      simp only [hk k h (x • 1), hk k' h (y • 1), sub_smul, ← hs]
      ring

end Cyclic

/-! ### The determinant with an alternating sign on both keys -/

section Clock

variable {m : ℕ}

/-- The keys' position map `(-1)^n A^n`, where `A` is a chunk rotation with angles `ϑ_c` in the
bases `P_c`. The queries' position map is `A^n = rotGroup P ϑ n`. -/
noncomputable def signedRot (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) (n : ℤ) :
    Chunked m 3 →L[ℝ] Chunked m 3 := (-1 : ℝ) ^ n • rotGroup P ϑ n

lemma signedRot_zero (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) :
    signedRot P ϑ 0 = 1 := by
  rw [signedRot, zpow_zero, one_smul, Int.cast_zero, OnePar.map_zero]

lemma signedRot_add (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) (a b : ℤ) :
    signedRot P ϑ (a + b) = signedRot P ϑ a * signedRot P ϑ b := by
  rw [signedRot, signedRot, signedRot, Int.cast_add, OnePar.map_add, zpow_add₀ (by norm_num),
    smul_mul_smul_comm]

/-- "Integer positions": `A^n`, `(-1)^n A^n`, `(-1)^n A^n` is relative for the determinant at
integer positions, where `A` is a chunk rotation. -/
theorem clock_relative (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) :
    IsRelativeInt (detForm m) (fun n => rotGroup P ϑ n) (signedRot P ϑ) (signedRot P ϑ) := by
  refine relativeInt_of_stab (fun a b => by rw [Int.cast_add, OnePar.map_add])
    (signedRot_add P ϑ) (signedRot_add P ϑ) fun n u v w => ?_
  have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_zpow]; norm_num
  have h2 := rotGroup_stab P ϑ n u v w
  simp only [signedRot, _root_.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h2 ⊢
  rw [h2, ← mul_assoc, h1, one_mul]

lemma clock_score (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) (q k k' : Chunked m 3) (x y : ℤ) :
    detForm m q (signedRot P ϑ x k) (signedRot P ϑ y k') = ∑ c, (P c).1.det *
      ((-1 : ℝ) ^ x * (-1 : ℝ) ^ y * det3 ((P c)⁻¹.1 *ᵥ q c)
        (rot3 (ϑ c * x) *ᵥ ((P c)⁻¹.1 *ᵥ k c)) (rot3 (ϑ c * y) *ᵥ ((P c)⁻¹.1 *ᵥ k' c))) := by
  simp only [signedRot, _root_.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [det_score_eq, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- "Integer positions": if on some chunk the angle of the rotation is not a multiple of `π`, the
score of `A^n`, `(-1)^n A^n`, `(-1)^n A^n` is not a sum of single-offset functions, for generic
inputs. -/
theorem clock_generic (P : Fin m → GL (Fin 3) ℝ) {ϑ : Fin m → ℝ} {c : Fin m}
    (hc : ∀ n : ℤ, ϑ c ≠ n * Real.pi) : ForGenericInputs fun q k k' =>
      ¬ ScoreSingleOffset (detForm m) (fun n : ℤ => rotGroup P ϑ n) (signedRot P ϑ)
        (signedRot P ϑ) q k k' := by
  simp only [scoreSingleOffset_iff (A := fun n : ℤ => (rotGroup P ϑ n : _ →L[ℝ] _))
    (by rw [Int.cast_zero, OnePar.map_zero]) (clock_relative P ϑ)]
  have hinv : ∀ d (u : Fin 3 → ℝ),
      (P d)⁻¹.1 *ᵥ (single c ((P c).1 *ᵥ u) d) = if d = c then u else 0 := fun d u => by
    by_cases h : d = c
    · subst h
      rw [single_same, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_mulVec, ite_eq_left rfl]
    · rw [single_ne h, mulVec_zero, ite_eq_right h]
  have h1 : ∀ x y : ℤ, detForm m (single c ((P c).1 *ᵥ Pi.single 0 1))
      (signedRot P ϑ x (single c ((P c).1 *ᵥ Pi.single 2 1)))
      (signedRot P ϑ y (single c ((P c).1 *ᵥ Pi.single 1 1))) =
        -((P c).1.det * ((-1) ^ x * (-1) ^ y * Real.cos (ϑ c * y))) := fun x y => by
    rw [clock_score, Finset.sum_eq_single c]
    · simp only [hinv, ite_true, det3_eq, rot3_mulVec]
      simp
    · intro d _ hd
      simp only [hinv, ite_eq_right hd, mulVec_zero, det3_eq]
      simp
    · simp
  refine generic_of_ne (1 : ℤ) 0 0 (u := single c ((P c).1 *ᵥ Pi.single 0 1))
    (v := single c ((P c).1 *ᵥ Pi.single 2 1)) (w := single c ((P c).1 *ᵥ Pi.single 1 1)) ?_
  have hs : Real.sin (ϑ c) ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    exact hc n hn.symm
  have hdet : (P c).1.det ≠ 0 := by
    have := (P c).isUnit
    rw [isUnit_iff_isUnit_det] at this
    exact this.ne_zero
  have h2 : tripleDiff (1 : ℤ) (fun x y : ℤ => detForm m (single c ((P c).1 *ᵥ Pi.single 0 1))
      (signedRot P ϑ x (single c ((P c).1 *ᵥ Pi.single 2 1)))
      (signedRot P ϑ y (single c ((P c).1 *ᵥ Pi.single 1 1)))) 0 0 =
        4 * (P c).1.det * Real.sin (ϑ c) ^ 2 := by
    simp only [tripleDiff, h1]
    have e1 : Real.cos (ϑ c * ((1 + 1 : ℤ) : ℝ)) = 1 - 2 * Real.sin (ϑ c) ^ 2 := by
      rw [show ϑ c * ((1 + 1 : ℤ) : ℝ) = 2 * ϑ c by push_cast; ring, Real.cos_two_mul]
      linear_combination 2 * Real.sin_sq_add_cos_sq (ϑ c)
    simp only [zero_add, e1]
    norm_num
    ring
  rw [h2]
  positivity

/-- "Integer positions": the scores of `A^n`, `(-1)^n A^n`, `(-1)^n A^n` are all sums of
single-offset functions if and only if on every chunk the angle of the rotation is a multiple of
`π`. The paper states that this map escapes if on some chunk the angle is not a multiple of `π`. -/
theorem clock_singleOffset_iff (P : Fin m → GL (Fin 3) ℝ) (ϑ : Fin m → ℝ) :
    (∀ q k k', ScoreSingleOffset (detForm m) (fun n : ℤ => rotGroup P ϑ n) (signedRot P ϑ)
      (signedRot P ϑ) q k k') ↔ ∀ c, ∃ n : ℤ, ϑ c = n * Real.pi := by
  constructor
  · intro h c
    by_contra hc
    push Not at hc
    exact (clock_generic P hc).not_forall h
  · intro h q k k'
    rw [scoreSingleOffset_iff (A := fun n : ℤ => (rotGroup P ϑ n : _ →L[ℝ] _))
      (by rw [Int.cast_zero, OnePar.map_zero]) (clock_relative P ϑ)]
    simp only [clock_score]
    refine SingleOffset.sum _ fun c _ => SingleOffset.const_mul ?_ _
    obtain ⟨n, hn⟩ := h c
    generalize (P c)⁻¹.1 *ᵥ q c = u
    generalize (P c)⁻¹.1 *ᵥ k c = v
    generalize (P c)⁻¹.1 *ᵥ k' c = w
    have hsin : ∀ x : ℤ, Real.sin (ϑ c * x) = 0 := fun x =>
      Real.sin_eq_zero_iff.2 ⟨n * x, by rw [hn]; push_cast; ring⟩
    have hcos : ∀ x : ℤ, Real.cos (ϑ c * x) = ((-1 : ℝ) ^ n) ^ x := fun x => by
      rw [hn, show (n : ℝ) * Real.pi * x = ((n * x : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_int_mul_pi, zpow_mul]
    have h1 : ∀ x y : ℤ, (-1 : ℝ) ^ x * (-1 : ℝ) ^ y = (-1 : ℝ) ^ (x - y) := fun x y => by
      rw [zpow_sub₀ (by norm_num), div_eq_mul_inv, ← inv_zpow]; norm_num
    have hsq : ∀ x : ℤ, (-1 : ℝ) ^ x * (-1 : ℝ) ^ x = 1 := fun x => by
      rw [← mul_zpow]; norm_num
    simp only [det3_eq, rot3_mulVec, cons_val, hsin, hcos, zero_mul, sub_zero, zero_add]
    rcases Int.even_or_odd n with he | ho
    · refine ⟨0, 0, fun z => (-1 : ℝ) ^ z * det3 u v w, fun x y => ?_⟩
      simp only [he.neg_one_zpow, one_zpow, ← h1, det3_eq, Pi.zero_apply]
      ring
    · refine ⟨fun x => (-1 : ℝ) ^ x * (v 2 * (u 1 * w 0 - u 0 * w 1)),
        fun y => (-1 : ℝ) ^ y * (w 2 * (u 0 * v 1 - u 1 * v 0)),
        fun _ => u 2 * (v 0 * w 1 - v 1 * w 0), fun x y => ?_⟩
      simp only [ho.neg_one_zpow]
      linear_combination ((-1 : ℝ) ^ y * (w 2 * (u 0 * v 1 - u 1 * v 0)) +
        (-1 : ℝ) ^ y * (-1 : ℝ) ^ y * (u 2 * (v 0 * w 1 - v 1 * w 0))) * hsq x +
        ((-1 : ℝ) ^ x * (v 2 * (u 1 * w 0 - u 0 * w 1)) + u 2 * (v 0 * w 1 - v 1 * w 0)) * hsq y

end Clock

/-! ### The 3-form at integer positions -/

section PhiInt

variable {m : ℕ}

/-- "Integer positions", the 3-form: if on some chunk no rate is a multiple of `2π`, the score at
integer positions is not a sum of single-offset functions, for generic inputs. -/
theorem phi_score_generic_int {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) {c : Fin m}
    (hc : ∀ j, ¬ IsZeroMod (ρ c j)) :
    ForGenericInputs fun q k k' => ¬ ScoreSingleOffset (phiForm m)
      (fun n : ℤ => torusGroup P ρ n) (fun n => torusGroup P ρ n) (fun n => torusGroup P ρ n)
      q k k' := by
  simp only [scoreSingleOffset_iff (A := fun n : ℤ => (torusGroup P ρ n : _ →L[ℝ] _))
    (by rw [Int.cast_zero, OnePar.map_zero])
    ((relative_iff_stab _ _ _ _).2 (torusGroup_stab hP hρ)).int]
  have h23 : ¬ IsZeroMod (ρ c 1 + ρ c 2) := fun ⟨n, hn⟩ =>
    hc 0 ⟨-n, by push_cast; linarith [hρ c]⟩
  obtain ⟨u, v, w, h⟩ := phi_tripleDiff_ne hP ρ c (tripleDiff_phase_one (hc 1) (hc 2) h23 0 0)
  refine generic_of_ne (1 : ℤ) 0 0 (u := u) (v := v) (w := w) ?_
  have := tripleDiff_int (fun x y : ℝ => phiForm m u (torusGroup P ρ x v) (torusGroup P ρ y w)) 0 0
  rw [Int.cast_zero] at this
  exact this.trans_ne h

/-- "Integer positions", the 3-form, both directions: the scores of all inputs at integer positions
are sums of single-offset functions if and only if on every chunk some rate is `≡ 0 (mod 2π)`. -/
theorem phi_score_singleOffset_int_iff {P : Fin m → GL (Fin 7) ℝ} (hP : ∀ c, P c ∈ G2)
    {ρ : Fin m → Fin 3 → ℝ} (hρ : ∀ c, ρ c 0 + ρ c 1 + ρ c 2 = 0) :
    (∀ q k k', ScoreSingleOffset (phiForm m) (fun n : ℤ => torusGroup P ρ n)
      (fun n => torusGroup P ρ n) (fun n => torusGroup P ρ n) q k k') ↔
        ∀ c, ∃ j, IsZeroMod (ρ c j) := by
  constructor
  · intro h c
    by_contra hc
    push Not at hc
    exact (phi_score_generic_int hP hρ hc).not_forall h
  · intro h q k k'
    rw [scoreSingleOffset_iff (A := fun n : ℤ => (torusGroup P ρ n : _ →L[ℝ] _))
      (by rw [Int.cast_zero, OnePar.map_zero])
      ((relative_iff_stab _ _ _ _).2 (torusGroup_stab hP hρ)).int]
    simp only [phi_score_split hP]
    refine (SingleOffset.sum _ fun c _ => (e0omega_singleOffset _ _ _ _).int).add
      (SingleOffset.sum _ fun c _ => ?_)
    simp only [reOmega_phase]
    refine SingleOffset.re (SingleOffset.sum _ fun σ _ => SingleOffset.const_mul ?_ _)
    have h1 : ρ c (σ 0) + ρ c (σ 1) + ρ c (σ 2) = 0 := by
      have := Equiv.sum_comp σ (ρ c)
      rwa [Fin.sum_univ_three, Fin.sum_univ_three, hρ] at this
    refine (phase_singleOffset_int_iff (h1 ▸ isZeroMod_zero)).2 ?_
    obtain ⟨k, hk⟩ := h c
    obtain ⟨j, rfl⟩ := σ.surjective k
    fin_cases j
    exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)]

/-- The rates `α_c = 256^{-2c/17}`, `β_c = 256^{-(2c+1)/17}`, `γ_c = -α_c - β_c` of the chunk `c` in
the arm `phi_torus` of the language model (Section 2). -/
noncomputable def ladder (c : ℕ) : Fin 3 → ℝ :=
  ![(256 : ℝ) ^ (-(2 * c / 17) : ℝ), (256 : ℝ) ^ (-((2 * c + 1) / 17) : ℝ),
    -(256 : ℝ) ^ (-(2 * c / 17) : ℝ) - (256 : ℝ) ^ (-((2 * c + 1) / 17) : ℝ)]

/-- "Integer positions": every rate of the ladder is at most `2` in absolute value and not zero, so
none is a multiple of `2π`. -/
theorem ladder_spec (c : ℕ) : ladder c 0 + ladder c 1 + ladder c 2 = 0 ∧
    ∀ j, |ladder c j| ≤ 2 ∧ ¬ IsZeroMod (ladder c j) := by
  have h : ∀ e : ℝ, 0 ≤ e → 0 < (256 : ℝ) ^ (-e) ∧ (256 : ℝ) ^ (-e) ≤ 1 := fun e he =>
    ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)⟩
  obtain ⟨a0, a1⟩ := h (2 * c / 17) (by positivity)
  obtain ⟨b0, b1⟩ := h ((2 * c + 1) / 17) (by positivity)
  have key : ∀ j, ladder c j ≠ 0 ∧ |ladder c j| ≤ 2 := fun j => by
    fin_cases j <;> simp only [ladder, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨a0.ne', abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact ⟨b0.ne', abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  exact ⟨by simp only [ladder, Matrix.cons_val]; ring, fun j => ⟨(key j).2,
    not_isZeroMod (key j).1 (by linarith [(key j).2, Real.pi_gt_three])⟩⟩

/-- The score of the arm `phi_torus` at the integer positions of the tokens is not a sum of
single-offset functions, for generic inputs. -/
theorem ladder_generic [NeZero m] : ForGenericInputs fun q k k' => ¬ ScoreSingleOffset (phiForm m)
    (fun n : ℤ => torusGroup (fun _ => 1) (fun c => ladder c) n)
    (fun n => torusGroup (fun _ => 1) (fun c => ladder c) n)
    (fun n => torusGroup (fun _ => 1) (fun c => ladder c) n) q k k' :=
  phi_score_generic_int (fun _ => one_mem _) (fun c => (ladder_spec c).1) (c := 0)
    fun j => ((ladder_spec _).2 j).2

end PhiInt

/-! ### Hadamard decays -/

/-- After Theorem 3.4 the paper reports a numerical check that the Hadamard form with decays is
not separable. This is the statement behind it: if for some coordinate the two rates `μ`, `ν` of
the keys and their sum are nonzero, the score is not a sum of single-offset functions, for generic
inputs. -/
theorem had_decay_generic {d : ℕ} (A B C : OnePar (Fin d → ℝ))
    (hr : IsRelative (hadForm d) A B C) {μ ν : Fin d → ℝ}
    (hB : ∀ t u i, B t u i = Real.exp (μ i * t) * u i)
    (hC : ∀ t u i, C t u i = Real.exp (ν i * t) * u i) {i : Fin d} (h1 : μ i ≠ 0) (h2 : ν i ≠ 0)
    (h3 : μ i + ν i ≠ 0) :
    ForGenericInputs fun q k k' => ¬ ScoreSingleOffset (hadForm d) A B C q k k' := by
  simp only [scoreSingleOffset_iff A.map_zero hr]
  have e : ∀ x y : ℝ, hadForm d (Pi.single i 1) (B x (Pi.single i 1)) (C y (Pi.single i 1)) =
      Real.exp (μ i * x) * Real.exp (ν i * y) := fun x y => by
    rw [hadForm_apply, had, Finset.sum_eq_single i]
    · simp [hB, hC]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  refine generic_of_ne (1 : ℝ) 0 0 (u := Pi.single i 1) (v := Pi.single i 1)
    (w := Pi.single i 1) ?_
  have key : ∀ {a : ℝ}, a ≠ 0 → Real.exp a - 1 ≠ 0 := fun ha =>
    sub_ne_zero.2 fun h => ha (Real.exp_eq_one_iff _ |>.1 h)
  have h4 := mul_ne_zero (mul_ne_zero (key h1) (key h2)) (key h3)
  have e2 : ∀ a : ℝ, Real.exp (a * (1 + 1)) = Real.exp a * Real.exp a := fun a => by
    rw [← Real.exp_add]; ring_nf
  convert h4 using 1
  simp only [tripleDiff, e, zero_add, e2, mul_one, mul_zero, Real.exp_zero, Real.exp_add]
  ring

end RotationsNotOrientation
