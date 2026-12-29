/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 7.6, the ranks at one point with integer coordinates.

The certificate in `ArityCertificate.lean` gives a square matrix of derivatives of `245` words at
the witness that is, up to nonzero factors for the rows, an integer matrix with an odd
determinant. So the `245` words have independent differentials. In the same way the gradients in the
eleventh element of the words that contain it span `J`.

The paper takes another integer point and calculates modulo the prime `2^61 - 1`. Its twelfth input
is not necessary: the eleventh point can be used again in its place.
-/
import AlbertPairChannels.ArityCertificate
import Mathlib.Data.ZMod.Basic

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

/-! ### Independence modulo two -/

/-- Vectors `f k` are independent if there are functionals `φ l` such that the matrix of the numbers
`φ l (f k)`, up to nonzero factors for the rows, is an integer matrix that is the unit matrix
modulo two. -/
lemma independent_of_odd {ι V : Type*} [Finite ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    {f : ι → V} (φ : ι → V →ₗ[ℝ] ℝ) {r : ι → ℝ} (hr : ∀ k, r k ≠ 0)
    (h : ∀ k l, ∃ q : ℤ, φ l (f k) = r k * q ∧ (q : ZMod 2) = if k = l then 1 else 0) :
    LinearIndependent ℝ f := by
  have := Fintype.ofFinite ι
  choose Q h1 h2 using h
  have h3 : (Matrix.of Q).det ≠ 0 := fun h0 => by
    have h4 : ((Matrix.of Q).det : ZMod 2) = 1 := by
      have h5 : (Matrix.of Q).map (Int.castRingHom (ZMod 2)) = 1 := by
        ext k l; rw [Matrix.one_apply]; exact h2 k l
      exact (RingHom.map_det (Int.castRingHom (ZMod 2)) (Matrix.of Q)).trans
        ((congrArg Matrix.det h5).trans Matrix.det_one)
    rw [h0] at h4
    exact absurd h4 (by decide)
  have h4 : ((Matrix.of Q).map (Int.castRingHom ℝ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (Int.cast_ne_zero (α := ℝ)).2 h3
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h5 : Matrix.vecMul (fun k => c k * r k) ((Matrix.of Q).map (Int.castRingHom ℝ)) = 0 := by
    funext l
    have h6 := congrArg (φ l) hc
    simp only [map_sum, map_smul, h1, smul_eq_mul, map_zero, ← mul_assoc] at h6
    exact h6
  exact (mul_eq_zero.1 (congrFun (Matrix.eq_zero_of_vecMul_eq_zero h4 h5) k)).resolve_right (hr k)

/-- The sum of the points `w` of the first list for which the number in the second list has the
binary digit number `t`. -/
noncomputable def testSum (t : ℕ) : List JZ → List ℕ → J
  | w :: W, b :: m => (if b.testBit t then w.toJ else 0) + testSum t W m
  | _, _ => 0

lemma inner_testSum {e : ℤ} (he : e ≠ 0) {g : JZ} (t : ℕ) : ∀ {W : List JZ} (m : List ℕ),
    divs e (W.map g.dot) → ∃ q : ℤ, ⟪g.toJ, testSum t W m⟫ = e * q ∧
      (q : ZMod 2) = if (xcomb e (W.map g.dot) m).testBit t then 1 else 0
  | [], m, _ => ⟨0, by simp [testSum], by simp [xcomb]⟩
  | w :: W, [], _ => ⟨0, by simp [testSum], by simp [xcomb]⟩
  | w :: W, b :: m, h => by
    simp only [divs, List.map_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨q, h1, h2⟩ := inner_testSum he t (W := W) m h.2
    obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero h.1
    refine ⟨(if b.testBit t then a else 0) + q, ?_, ?_⟩
    · rw [testSum, inner_add_right, h1]
      split_ifs
      · rw [JZ.inner_toJ, ha]; push_cast; ring
      · simp
    · rw [List.map_cons, xcomb, Nat.testBit_xor, ha, Int.mul_ediv_cancel_left _ he, Int.cast_add,
        h2]
      rcases Int.emod_two_eq_zero_or_one a with h4 | h4
      · have h3 : (a : ZMod 2) = 0 := (ZMod.intCast_eq_intCast_iff a 0 2).2 h4
        have h5 : a.natAbs % 2 = 0 := by omega
        rw [h5, zero_mul, Nat.zero_testBit, Bool.false_xor]
        cases b.testBit t <;> simp [h3]
      · have h3 : (a : ZMod 2) = 1 := (ZMod.intCast_eq_intCast_iff a 1 2).2 h4
        have h5 : a.natAbs % 2 = 1 := by omega
        have h6 : (1 + 1 : ZMod 2) = 0 := by decide
        rw [h5, one_mul]
        cases b.testBit t <;> cases (xcomb e (W.map g.dot) m).testBit t <;> simp [h3, h6]

/-! ### The rows at integer points -/

/-- The factors `1/3` of the mixed cubic rows. -/
noncomputable def s4 : Fin 4 → ℝ := ![1, 1 / 3, 1 / 3, 1]

lemma toJ_g4 (x y : JZ) (i : Fin 4) : g4 x.toJ y.toJ i = s4 i • (gz4 x y i).toJ := by
  fin_cases i
  exacts [eq_one_smul' rfl, congrArg (_ • ·) (JZ.toJ_cross x y).symm,
    congrArg (_ • ·) (JZ.toJ_sharp y).symm, eq_one_smul' (toJ_sharps x y)]

lemma toJ_h4 (x y : JZ) (i : Fin 4) : h4 x.toJ y.toJ i = s4 i • (hz4 x y i).toJ := by
  fin_cases i
  exacts [eq_one_smul' rfl, congrArg (_ • ·) (JZ.toJ_sharp x).symm,
    congrArg (_ • ·) (JZ.toJ_cross x y).symm, eq_one_smul' (toJ_sharps y x)]

lemma s4_ne_zero (i : Fin 4) : s4 i ≠ 0 := by fin_cases i <;> norm_num [s4]

lemma pow3_ne_zero : ∀ i, pow3 i ≠ 0 := by decide
lemma pow4_ne_zero : ∀ i, pow4 i ≠ 0 := by decide

lemma dots_eq (x : JZ) : testZ.map x.dot = dots x := by
  simp only [testZ, dots, dotsO, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    JZ.dot, OZ.dot, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma wordNum_injective : Function.Injective wordNum := by
  have h : ∀ j j' : Fin 11, j < j' →
      (j * (j - 1) / 2 + j : ℕ) ≤ j' * (j' - 1) / 2 := by decide +kernel
  rintro (⟨i, t⟩ | ⟨⟨⟨i, j⟩, hij⟩, t⟩) (⟨i', t'⟩ | ⟨⟨⟨i', j'⟩, hij'⟩, t'⟩) he
  · change 3 * (i : ℕ) + t = 3 * i' + t' at he
    have h1 : i = i' := by omega
    have h2 : t = t' := by omega
    rw [h1, h2]
  · change 3 * (i : ℕ) + t = 33 + 4 * (j' * (j' - 1) / 2 + i') + t' at he
    omega
  · change 33 + 4 * (j * (j - 1) / 2 + i : ℕ) + t = 3 * (i' : ℕ) + t' at he
    omega
  · change 33 + 4 * (j * (j - 1) / 2 + i : ℕ) + t = 33 + 4 * (j' * (j' - 1) / 2 + i') + t' at he
    change i < j at hij
    change i' < j' at hij'
    have h0 : j = j' := by
      rcases lt_trichotomy j j' with h1 | h1 | h1
      · have := h j j' h1
        omega
      · exact h1
      · have := h j' j h1
        omega
    subst h0
    have h1 : i = i' := by omega
    have h2 : t = t' := by omega
    subst h1 h2
    rfl

/-! ### The ranks at the witness -/

/-- The eleven points of the witness. -/
noncomputable def arityPt (i : Fin 11) : J := (zArity i).toJ

lemma bit_two_pow (k l : ℕ) :
    (if (2 ^ k).testBit l then 1 else 0 : ZMod 2) = if k = l then 1 else 0 := by
  rw [Nat.testBit_two_pow]; simp

lemma bit_xor (a b t : ℕ) : (if (a ^^^ b).testBit t then 1 else 0 : ZMod 2) =
    (if a.testBit t then 1 else 0) + if b.testBit t then 1 else 0 := by
  have h6 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [Nat.testBit_xor]
  cases a.testBit t <;> cases b.testBit t <;> simp [h6]

/-- **Proposition 7.6**, the ranks (a) and (b): at the witness the words with the numbers
`0, …, 244` have independent differentials. These are the `210` words of the first ten elements and
`35` of the words that contain the eleventh one; the words of the pairs `(9, 11)` and `(10, 11)`
are left out. -/
theorem independent_245 :
    LinearIndependent ℝ fun k : {k : WordIdx 11 // wordNum k < 245} => dWords arityPt k.1 := by
  have hk' : ∀ k l : {k : WordIdx 11 // wordNum k < 245}, wordNum k.1 = wordNum l.1 ↔ k = l :=
    fun k l => wordNum_injective.eq_iff.trans Subtype.ext_iff.symm
  refine independent_of_odd (fun l => (ContinuousLinearMap.apply ℝ ℝ
      (fun i => testSum (wordNum l.1) testZ (certB i) : Fin 11 → J)).toLinearMap)
    (r := fun k => Sum.elim (fun m => (pow3 m.2 : ℝ)) (fun m => s4 m.2 * pow4 m.2) k.1) ?_ ?_
  · rintro ⟨k | k, hk⟩
    · exact Int.cast_ne_zero.2 (pow3_ne_zero _)
    · exact mul_ne_zero (s4_ne_zero _) (Int.cast_ne_zero.2 (pow4_ne_zero _))
  · rintro ⟨k | k, hk⟩ l
    · obtain ⟨h1, h2⟩ := check_one k.1 k.2
      obtain ⟨q, h3, h4⟩ := inner_testSum (pow3_ne_zero k.2) (wordNum l.1) (certB k.1) (W := testZ)
        (by rw [dots_eq]; exact h1)
      refine ⟨q, ?_, ?_⟩
      · change dWords arityPt (.inl k) _ = _
        rw [dWords_inl, arityPt, toJ_g3]; exact h3
      · rw [h4, dots_eq, h2, bit_two_pow]
        exact if_congr (hk' ⟨.inl k, hk⟩ l) rfl rfl
    · obtain ⟨h1, h1', h2⟩ := check_two k.1.1.2 k.1.1.1 k.1.2 k.2 hk
      obtain ⟨q, h3, h4⟩ := inner_testSum (pow4_ne_zero k.2) (wordNum l.1) (certB k.1.1.1)
        (W := testZ) (by rw [dots_eq]; exact h1)
      obtain ⟨q', h3', h4'⟩ := inner_testSum (pow4_ne_zero k.2) (wordNum l.1) (certB k.1.1.2)
        (W := testZ) (by rw [dots_eq]; exact h1')
      refine ⟨q + q', ?_, ?_⟩
      · change dWords arityPt (.inr k) _ = s4 k.2 * pow4 k.2 * _
        rw [dWords_inr, arityPt, arityPt, toJ_g4, toJ_h4, real_inner_smul_left,
          real_inner_smul_left, h3, h3']
        push_cast; ring
      · rw [Int.cast_add, h4, h4', ← bit_xor, dots_eq, dots_eq, h2, bit_two_pow]
        exact if_congr (hk' ⟨.inr k, hk⟩ l) rfl rfl

/-- **Proposition 7.6**, the rank (c): the gradients in the eleventh element of the words that
contain it span `J`. The three unary words and the words of the pairs with the first six elements
are enough. -/
theorem last_span {v : J} (h1 : ∀ t, ⟪g3 (arityPt 10) t, v⟫ = 0)
    (h2 : ∀ (i : Fin 6) (t : Fin 4), ⟪h4 (arityPt (i.castLE (by decide))) (arityPt 10) t, v⟫ = 0) :
    v = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 ⊕ Fin 6 × Fin 4 → J, f = Sum.elim (g3 (arityPt 10))
      fun k : Fin 6 × Fin 4 => h4 (arityPt (k.1.castLE (by decide))) (arityPt 10) k.2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 ⊕ Fin 6 × Fin 4 → ℕ, c = Sum.elim (fun t : Fin 3 => (t : ℕ))
    fun k : Fin 6 × Fin 4 => 3 + 4 * (k.1 : ℕ) + k.2 := ⟨_, rfl⟩
  have hi : ∀ k l, c k = c l ↔ k = l := by subst hc; decide +kernel
  have h3 : LinearIndependent ℝ f := by
    refine independent_of_odd (fun l => (innerSL ℝ (testSum (c l) testZ certL)).toLinearMap)
      (r := Sum.elim (fun t => (pow3 t : ℝ)) (fun m => s4 m.2 * pow4 m.2)) ?_ ?_
    · rintro (t | k)
      · exact Int.cast_ne_zero.2 (pow3_ne_zero _)
      · exact mul_ne_zero (s4_ne_zero _) (Int.cast_ne_zero.2 (pow4_ne_zero _))
    · subst hf
      rintro (t | k) l
      · obtain ⟨q, h3, h4⟩ := inner_testSum (pow3_ne_zero t) (c l) certL (W := testZ)
          (by rw [dots_eq]; exact (check_one 10 t).1)
        refine ⟨q, ?_, ?_⟩
        · change ⟪testSum (c l) testZ certL, g3 (arityPt 10) t⟫ = _
          rw [real_inner_comm, arityPt, toJ_g3]; exact h3
        · rw [h4, dots_eq, check_last.1 t, bit_two_pow]
          exact if_congr (by rw [← hi, hc]; rfl) rfl rfl
      · have hk : (k.1.castLE (by decide) : Fin 11) < 10 := by
          obtain ⟨⟨i, hi⟩, t⟩ := k
          exact Fin.lt_def.2 (by change i < 10; omega)
        have hn : wordNum (.inr (⟨(k.1.castLE (by decide), 10), hk⟩, k.2)) < 245 := by
          obtain ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := k
          change 33 + 4 * (10 * (10 - 1) / 2 + i) + t < 245
          omega
        obtain ⟨q, h3, h4⟩ := inner_testSum (pow4_ne_zero k.2) (c l) certL (W := testZ)
          (by rw [dots_eq]; exact (check_two _ _ hk _ hn).2.1)
        refine ⟨q, ?_, ?_⟩
        · change ⟪testSum (c l) testZ certL, AlbertPairChannels.h4 _ (arityPt 10) k.2⟫ =
            s4 k.2 * pow4 k.2 * _
          rw [real_inner_comm, arityPt, arityPt, toJ_h4, real_inner_smul_left, h3, mul_assoc]
        · rw [h4, dots_eq, check_last.2 k.1 k.2, bit_two_pow]
          exact if_congr (by rw [← hi, hc]; rfl) rfl rfl
  have h4 := h3.span_eq_top_of_card_eq_finrank' (by rw [finrank_J]; rfl)
  have h5 : ∀ x ∈ Submodule.span ℝ (Set.range f), ⟪x, v⟫ = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      subst hf
      rcases k with t | k
      exacts [h1 t, h2 k.1 k.2]
    | zero => exact inner_zero_left _
    | add x y _ _ h h' => rw [inner_add_left, h, h', add_zero]
    | smul r x _ h => rw [real_inner_smul_left, h, mul_zero]
  exact inner_self_eq_zero.1 (h5 v (h4 ▸ Submodule.mem_top))

end AlbertPairChannels
