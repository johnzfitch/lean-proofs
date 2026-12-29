/-
Proposition 6.2 of "The Wobble Bound for Mayer Partitions": a partition of points on a circle into
three equal groups that maximizes `|det M|` has at least two groups that are arcs.

The exchange step is the paper's. Two facts replace the sentence "a line cuts the circle into two
arcs": `no_alternation_of_angles` for points on the circle, coincident points included, and
`no_alternation_of_convex` for any points in strictly convex position.
-/
import MayerWobble.Basic
import MayerWobble.Cyclic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic

namespace MayerWobble

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### The determinant in terms of the group sums -/

/-- The group sum `S_k`. -/
noncomputable def gsum (v : ι → Plane) (π : ι → Fin 3) (k : Fin 3) : Plane := ∑ i ∈ group π k, v i

/-- `D = S₁ × S₂ + S₂ × S₃ + S₃ × S₁`. -/
noncomputable def D (v : ι → Plane) (π : ι → Fin 3) : ℝ :=
  cross (gsum v π 0) (gsum v π 1) + cross (gsum v π 1) (gsum v π 2) +
    cross (gsum v π 2) (gsum v π 0)

lemma det_mayer (m : ℕ) (v : ι → Plane) (π : ι → Fin 3) :
    (mayer m v π).det = (1 / (m : ℝ)) ^ 2 * D v π := by
  rw [mayer, det_rows]
  simp only [centroid, D, gsum, cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The identity `m² det M(π) = D` of the paper. -/
lemma sq_mul_det_mayer {m : ℕ} (hm : 0 < m) (v : ι → Plane) (π : ι → Fin 3) :
    (m : ℝ) ^ 2 * (mayer m v π).det = D v π := by
  have : (m : ℝ) ≠ 0 := by positivity
  rw [det_mayer]; field_simp

@[simp] lemma cross_self (x : Plane) : cross x x = 0 := by rw [cross]; ring

/-- `U_k = S_{k+1} - S_{k+2}`, the coefficient of a change of `S_k` in `D`. -/
noncomputable def U (v : ι → Plane) (π : ι → Fin 3) : Fin 3 → Plane :=
  ![gsum v π 1 - gsum v π 2, gsum v π 2 - gsum v π 0, gsum v π 0 - gsum v π 1]

/-- If two of the `U_k` agree, the three group sums are collinear and `D = 0`. -/
lemma U_injective {v : ι → Plane} {π : ι → Fin 3} (h : D v π ≠ 0) :
    Function.Injective (U v π) := by
  have h1 : D v π = cross (U v π 0) (U v π 1) := by simp [D, U, cross]; ring
  have h2 : D v π = cross (U v π 1) (U v π 2) := by simp [D, U, cross]; ring
  have h3 : D v π = cross (U v π 2) (U v π 0) := by simp [D, U, cross]; ring
  intro p q hpq
  by_contra hne
  apply h
  fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hpq hne
  · exact absurd trivial hne
  · rw [h1, hpq, cross_self]
  · rw [h3, hpq, cross_self]
  · rw [h1, hpq, cross_self]
  · exact absurd trivial hne
  · rw [h2, hpq, cross_self]
  · rw [h3, hpq, cross_self]
  · rw [h2, hpq, cross_self]
  · exact absurd trivial hne

/-! ### Exchanging two points -/

lemma gsum_eq (v : ι → Plane) (π : ι → Fin 3) (k : Fin 3) :
    gsum v π k = ∑ i, if π i = k then v i else 0 := by
  rw [gsum, group, sum_filter]

lemma gsum_swap [DecidableEq ι] (v : ι → Plane) (π : ι → Fin 3) (i j : ι) (k : Fin 3) :
    gsum v (π ∘ Equiv.swap i j) k =
      gsum v π k + ((if π i = k then v j - v i else 0) + if π j = k then v i - v j else 0) := by
  rw [← sub_eq_iff_eq_add', gsum_eq, gsum_eq]
  have h : ∑ x, (if (π ∘ Equiv.swap i j) x = k then v x else 0) =
      ∑ x, if π x = k then v (Equiv.swap i j x) else 0 := by
    rw [← Equiv.sum_comp (Equiv.swap i j)]
    simp
  rw [h, ← sum_sub_distrib]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Finset.sum_eq_add i j hij]
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      congr 1 <;> split_ifs <;> simp
    · intro x _ hx
      rw [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, sub_self]
    · simp
    · simp

/-- Exchanging `v_i` and `v_j` changes `D` by `(v_j - v_i) × (U_p - U_q)`, where `p`, `q` are the
groups of `i` and `j`. -/
lemma D_swap [DecidableEq ι] (v : ι → Plane) (π : ι → Fin 3) (i j : ι) :
    D v (π ∘ Equiv.swap i j) = D v π + cross (v j - v i) (U v π (π i) - U v π (π j)) := by
  simp only [D, gsum_swap]
  generalize π i = p
  generalize π j = q
  fin_cases p <;> fin_cases q <;> simp [U, cross] <;> ring

lemma isEqualPartition_comp {m : ℕ} {π : ι → Fin 3} (hπ : IsEqualPartition m π)
    (e : Equiv.Perm ι) : IsEqualPartition m (π ∘ e) := by
  classical
  intro k
  rw [← hπ k]
  refine card_bij (fun i _ => e i) (fun i hi => by simpa using hi) (fun i _ j _ h => e.injective h)
    fun j hj => ⟨e.symm j, by simpa using hj, by simp⟩

/-- At a maximizer of `|D|` no exchange increases `|D|`: with `s = ±1` the sign of `D`, the linear
functional `x ↦ x × s(U_p - U_q)` is at least as large on the group `p` as on the group `q`. -/
lemma exists_separation {m : ℕ} {v : ι → Plane} {π : ι → Fin 3} (hπ : IsEqualPartition m π)
    (hmax : ∀ π', IsEqualPartition m π' → |D v π'| ≤ |D v π|) (hne : D v π ≠ 0) :
    ∃ W : Fin 3 → Plane, Function.Injective W ∧
      ∀ i j, cross (v j) (W (π i) - W (π j)) ≤ cross (v i) (W (π i) - W (π j)) := by
  classical
  obtain ⟨s, hs, hsD⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * D v π = |D v π| := by
    rcases abs_choice (D v π) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨fun k => s • U v π k, fun p q h => U_injective hne (smul_right_injective _ hs0 h), ?_⟩
  intro i j
  have h1 := hmax _ (isEqualPartition_comp hπ (Equiv.swap i j))
  have h2 : s * D v (π ∘ Equiv.swap i j) ≤ |D v (π ∘ Equiv.swap i j)| := by
    rcases hs with rfl | rfl
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have h3 : s * cross (v j - v i) (U v π (π i) - U v π (π j)) ≤ 0 := by
    have := D_swap v π i j
    rw [this] at h1 h2
    linarith
  have h4 : cross (v j) (s • U v π (π i) - s • U v π (π j)) -
      cross (v i) (s • U v π (π i) - s • U v π (π j)) =
      s * cross (v j - v i) (U v π (π i) - U v π (π j)) := by
    simp [cross]; ring
  linarith

/-! ### No alternation: points on the circle, coincidences allowed -/

/-- `w₂ cos x + w₁ sin x`, the derivative of `x ↦ pt x × w`. -/
noncomputable def tilt (w : Plane) (x : ℝ) : ℝ := w 1 * Real.cos x + w 0 * Real.sin x

lemma tilt_sub (w w' : Plane) (x : ℝ) : tilt (w - w') x = tilt w x - tilt w' x := by
  simp [tilt]; ring

lemma cross_pt_sub (w : Plane) (a b : ℝ) :
    cross (pt b) w - cross (pt a) w = 2 * Real.sin ((b - a) / 2) * tilt w ((a + b) / 2) := by
  have h1 := Real.sin_sub_sin b a
  have h2 := Real.cos_sub_cos b a
  rw [show (b + a) / 2 = (a + b) / 2 by ring] at h1 h2
  simp only [cross, pt_zero, pt_one, tilt]
  linear_combination w 1 * h1 - w 0 * h2

/-- A sinusoid that is `≤ 0`, `≥ 0`, `≤ 0` at `X`, `X + α`, `X + α + β` and `≤ 0` at `X + β`, with
`0 < α, β < π`, vanishes identically. -/
lemma tilt_eq_zero {w : Plane} {X α β : ℝ} (hα : 0 < α) (hα' : α < Real.pi) (hβ : 0 < β)
    (hβ' : β < Real.pi) (h1 : tilt w X ≤ 0) (h2 : 0 ≤ tilt w (X + α))
    (h3 : tilt w (X + α + β) ≤ 0) (h0 : tilt w (X + β) ≤ 0) : w = 0 := by
  have sα := Real.sin_pos_of_pos_of_lt_pi hα hα'
  have sβ := Real.sin_pos_of_pos_of_lt_pi hβ hβ'
  have cα := Real.sin_sq_add_cos_sq α
  have cβ := Real.sin_sq_add_cos_sq β
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = -(w 1 * Real.sin X) + w 0 * Real.cos X := ⟨_, rfl⟩
  have ex : ∀ y, tilt w (X + y) = tilt w X * Real.cos y + Q * Real.sin y := fun y => by
    rw [hQ, tilt, tilt, Real.cos_add, Real.sin_add]; ring
  have e3 := ex (α + β)
  rw [← add_assoc] at e3
  have id1 : tilt w (X + α) * Real.sin (α + β) =
      tilt w X * Real.sin β + tilt w (X + α + β) * Real.sin α := by
    rw [ex α, e3, Real.sin_add, Real.cos_add]
    linear_combination (tilt w X * Real.sin β) * cα
  have id2 : tilt w (X + β) * Real.sin (α + β) =
      tilt w X * Real.sin α + tilt w (X + α + β) * Real.sin β := by
    rw [ex β, e3, Real.sin_add, Real.cos_add]
    linear_combination (tilt w X * Real.sin α) * cβ
  have id3 : tilt w (X + α) * Real.sin β - tilt w (X + β) * Real.sin α =
      tilt w X * Real.sin (β - α) := by
    rw [ex α, ex β, Real.sin_sub]; ring
  have hX : tilt w X = 0 := by
    have p1 : tilt w X * Real.sin β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 sβ.le
    have p2 : tilt w (X + α + β) * Real.sin α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h3 sα.le
    have p3 : tilt w X * Real.sin α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 sα.le
    have p4 : tilt w (X + α + β) * Real.sin β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h3 sβ.le
    rcases le_total 0 (Real.sin (α + β)) with hs | hs
    · have : 0 ≤ tilt w (X + α) * Real.sin (α + β) := mul_nonneg h2 hs
      have h : tilt w X * Real.sin β = 0 := by linarith
      exact (mul_eq_zero.mp h).resolve_right sβ.ne'
    · have : 0 ≤ tilt w (X + β) * Real.sin (α + β) := mul_nonneg_of_nonpos_of_nonpos h0 hs
      have h : tilt w X * Real.sin α = 0 := by linarith
      exact (mul_eq_zero.mp h).resolve_right sα.ne'
  have hQ0 : Q = 0 := by
    rw [hX, zero_mul] at id3
    have p1 : 0 ≤ tilt w (X + α) * Real.sin β := mul_nonneg h2 sβ.le
    have p2 : tilt w (X + β) * Real.sin α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 sα.le
    have h : tilt w (X + α) * Real.sin β = 0 := by linarith
    have h' := (mul_eq_zero.mp h).resolve_right sβ.ne'
    rw [ex α, hX, zero_mul, zero_add] at h'
    exact (mul_eq_zero.mp h').resolve_right sα.ne'
  have cX := Real.sin_sq_add_cos_sq X
  rw [tilt] at hX
  rw [hQ] at hQ0
  ext i
  fin_cases i
  · change w 0 = 0
    linear_combination Real.sin X * hX + Real.cos X * hQ0 - w 0 * cX
  · change w 1 = 0
    linear_combination Real.cos X * hX - Real.sin X * hQ0 - w 1 * cX

/-- Points of the circle listed in cyclic order by their angles, with coincident points ordered by
the tilt of their colour: colours separated in pairs by lines do not alternate. -/
lemma no_alternation_of_angles {n : ℕ} {θ : Fin n → ℝ} {χ : Fin n → Fin 3} {W : Fin 3 → Plane}
    (hmono : Monotone θ) (hspan : ∀ i j, θ j < θ i + 2 * Real.pi) (hW : Function.Injective W)
    (hsep : ∀ i j, cross (pt (θ j)) (W (χ i) - W (χ j)) ≤ cross (pt (θ i)) (W (χ i) - W (χ j)))
    (htie : ∀ i j, i < j → θ i = θ j →
      toLex (tilt (W (χ i)) (θ i), χ i) ≤ toLex (tilt (W (χ j)) (θ j), χ j)) :
    NoAlternation χ := by
  -- for `i` before `j`, the tilt of `W_p - W_q` at the midpoint is `≤ 0`
  have mid : ∀ i j, i < j → tilt (W (χ i) - W (χ j)) ((θ i + θ j) / 2) ≤ 0 := by
    intro i j hij
    rcases (hmono hij.le).lt_or_eq with h | h
    · have h1 := hsep i j
      have h2 := cross_pt_sub (W (χ i) - W (χ j)) (θ i) (θ j)
      have h3 : 0 < Real.sin ((θ j - θ i) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hspan i j])
      by_contra hc
      push Not at hc
      have : 0 < 2 * Real.sin ((θ j - θ i) / 2) *
        tilt (W (χ i) - W (χ j)) ((θ i + θ j) / 2) := by positivity
      linarith
    · have h1 := htie i j hij h
      rw [Prod.Lex.toLex_le_toLex] at h1
      rw [show (θ i + θ j) / 2 = θ i by rw [← h]; ring, tilt_sub]
      rcases h1 with h1 | h1
      · rw [← h] at h1; linarith
      · have := h1.1; simp only at this; rw [← h] at this; linarith
  -- three consecutive points of colours `p q p` do not all coincide
  have three : ∀ i j k, i < j → j < k → χ i = χ k → χ i ≠ χ j → θ i < θ k := by
    intro i j k hij hjk hik hne
    refine lt_of_le_of_ne (hmono (hij.trans hjk).le) fun h => hne ?_
    have hj : θ i = θ j := le_antisymm (hmono hij.le) (h ▸ hmono hjk.le)
    have h1 := htie i j hij hj
    have h2 := htie j k hjk (hj.symm.trans h)
    rw [← hik, ← h] at h2
    have := le_antisymm h1 h2
    exact congrArg (fun x => (ofLex x).2) this
  intro i j k l hij hjk hkl hik hjl
  by_contra hne
  have m1 := mid i j hij
  have m2 := mid j k hjk
  have m3 := mid k l hkl
  have m0 := mid i l (hij.trans (hjk.trans hkl))
  rw [← hik] at m2 m3
  rw [← hjl] at m3 m0
  have a1 := three i j k hij hjk hik hne
  have a2 := three j k l hjk hkl hjl (fun h => hne (hik.trans h.symm))
  have s1 := hspan i l
  have b1 := hmono hij.le
  have b2 := hmono hjk.le
  have b3 := hmono hkl.le
  have := tilt_eq_zero (w := W (χ i) - W (χ j)) (X := (θ i + θ j) / 2)
    (α := (θ k - θ i) / 2) (β := (θ l - θ j) / 2) (by linarith) (by linarith) (by linarith)
    (by linarith) m1 ?_ ?_ ?_
  · exact hne (hW (sub_eq_zero.mp this))
  · rw [show (θ i + θ j) / 2 + (θ k - θ i) / 2 = (θ j + θ k) / 2 by ring]
    rw [tilt_sub] at m2 ⊢
    linarith
  · rwa [show (θ i + θ j) / 2 + (θ k - θ i) / 2 + (θ l - θ j) / 2 = (θ k + θ l) / 2 by ring]
  · rwa [show (θ i + θ j) / 2 + (θ l - θ j) / 2 = (θ i + θ l) / 2 by ring]

/-! ### No alternation: points in strictly convex position -/

/-- Points listed in the order of a strictly convex polygon: colours separated in pairs by lines do
not alternate. -/
lemma no_alternation_of_convex {n : ℕ} {P : Fin n → Plane} {χ : Fin n → Fin 3} {W : Fin 3 → Plane}
    (hconv : ∀ i j k, i < j → j < k → signedArea (P i) (P j) (P k) < 0)
    (hW : Function.Injective W)
    (hsep : ∀ i j, cross (P j) (W (χ i) - W (χ j)) ≤ cross (P i) (W (χ i) - W (χ j))) :
    NoAlternation χ := by
  intro i j k l hij hjk hkl hik hjl
  by_contra hne
  have h1 := hsep i j
  have h2 := hsep i l
  have h3 := hsep k j
  have h4 := hsep k l
  rw [← hik] at h3 h4
  rw [← hjl] at h2 h4
  have T1 := hconv j k l hjk hkl
  have T2 := hconv i k l (hij.trans hjk) hkl
  have T3 := hconv i j l hij (hjk.trans hkl)
  have T4 := hconv i j k hij hjk
  apply hne
  apply hW
  rw [← sub_eq_zero]
  generalize W (χ i) - W (χ j) = w at *
  generalize P i = a at *
  generalize P j = b at *
  generalize P k = c at *
  generalize P l = d at *
  have e1 : signedArea b c d * cross a w - signedArea a c d * cross b w +
      signedArea a b d * cross c w - signedArea a b c * cross d w = 0 := by
    simp only [signedArea, cross]; ring
  have e2 : signedArea b c d - signedArea a c d + signedArea a b d - signedArea a b c = 0 := by
    simp only [signedArea]; ring
  -- all four values of the functional agree
  obtain ⟨t, ht⟩ : ∃ t, t = max (cross b w) (cross d w) := ⟨_, rfl⟩
  have tb : cross b w ≤ t := ht ▸ le_max_left _ _
  have td : cross d w ≤ t := ht ▸ le_max_right _ _
  have ta : t ≤ cross a w := ht ▸ max_le h1 h2
  have tc : t ≤ cross c w := ht ▸ max_le h3 h4
  have q1 : signedArea b c d * (cross a w - t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg T1.le (by linarith)
  have q2 : 0 ≤ signedArea a c d * (cross b w - t) :=
    mul_nonneg_of_nonpos_of_nonpos T2.le (by linarith)
  have q3 : signedArea a b d * (cross c w - t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg T3.le (by linarith)
  have q4 : 0 ≤ signedArea a b c * (cross d w - t) :=
    mul_nonneg_of_nonpos_of_nonpos T4.le (by linarith)
  have sum : signedArea b c d * (cross a w - t) - signedArea a c d * (cross b w - t) +
      signedArea a b d * (cross c w - t) - signedArea a b c * (cross d w - t) = 0 := by
    linear_combination e1 - t * e2
  have fa : cross a w - t = 0 :=
    (mul_eq_zero.mp (show signedArea b c d * (cross a w - t) = 0 by linarith)).resolve_left T1.ne
  have fb : cross b w - t = 0 :=
    (mul_eq_zero.mp (show signedArea a c d * (cross b w - t) = 0 by linarith)).resolve_left T2.ne
  have fc : cross c w - t = 0 :=
    (mul_eq_zero.mp (show signedArea a b d * (cross c w - t) = 0 by linarith)).resolve_left T3.ne
  have g1 : cross b w - cross a w = 0 := by linarith
  have g2 : cross c w - cross a w = 0 := by linarith
  rw [cross, cross] at g1 g2
  have z0 : signedArea a b c * w 0 = 0 := by
    rw [signedArea]; linear_combination (1/2) * (c 0 - a 0) * g1 - (1/2) * (b 0 - a 0) * g2
  have z1 : signedArea a b c * w 1 = 0 := by
    rw [signedArea]; linear_combination (1/2) * (c 1 - a 1) * g1 - (1/2) * (b 1 - a 1) * g2
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp z0).resolve_left T4.ne
  · exact (mul_eq_zero.mp z1).resolve_left T4.ne

/-! ### Proposition 6.2 -/

lemma card_colour_comp {n m : ℕ} (e : Fin n ≃ ι) {π : ι → Fin 3} (hπ : IsEqualPartition m π)
    (p : Fin 3) : (colour (π ∘ e) p).card = m := by
  rw [← hπ p]
  refine card_bij (fun i _ => e i) (fun i hi => by simpa using hi) (fun i _ j _ h => e.injective h)
    fun j hj => ⟨e.symm j, by simpa using hj, by simp⟩

lemma abs_D_le_iff {m : ℕ} (hm : 0 < m) (v : ι → Plane) (π π' : ι → Fin 3) :
    |(mayer m v π').det| ≤ |(mayer m v π).det| ↔ |D v π'| ≤ |D v π| := by
  have : (0 : ℝ) < (1 / (m : ℝ)) ^ 2 := by positivity
  rw [det_mayer, det_mayer, abs_mul, abs_mul, abs_of_pos this]
  exact mul_le_mul_iff_right₀ this

/-- **Proposition 6.2 (optimal partitions consist of arcs).** Let `v_i = pt (φ i)` be `3m` points
of the circle, not all of whose equal partitions have determinant zero, and let `π` maximize
`|det M(π)|`. Then the points can be listed in cyclic order (`e`, with nondecreasing angles `θ` in
`[0, 2π)`; coincident points in a suitable order) so that two of the groups consist of `m`
consecutive points. -/
theorem arcs_of_maximizer {m : ℕ} (φ : ι → ℝ) (hcard : Fintype.card ι = 3 * m) {π : ι → Fin 3}
    (hπ : IsEqualPartition m π)
    (hmax : ∀ π', IsEqualPartition m π' →
      |(mayer m (pt ∘ φ) π').det| ≤ |(mayer m (pt ∘ φ) π).det|)
    (hne : ∃ π', IsEqualPartition m π' ∧ (mayer m (pt ∘ φ) π').det ≠ 0) :
    ∃ (e : Fin (3 * m) ≃ ι) (θ : Fin (3 * m) → ℝ),
      Monotone θ ∧ (∀ j, θ j ∈ Set.Ico 0 (2 * Real.pi)) ∧ (∀ j, pt (θ j) = pt (φ (e j))) ∧
      ∃ p q : Fin 3, p ≠ q ∧ IsArc m (colour (π ∘ e) p) ∧ IsArc m (colour (π ∘ e) q) := by
  obtain ⟨π₀, h₀, hd₀⟩ := hne
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [det_mayer] at hd₀; simp at hd₀
    · exact h
  have hd : (mayer m (pt ∘ φ) π).det ≠ 0 := fun h => by
    have := hmax π₀ h₀
    rw [h, abs_zero] at this
    exact hd₀ (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))
  have hD : D (pt ∘ φ) π ≠ 0 := by
    rw [← sq_mul_det_mayer hm]
    exact mul_ne_zero (by positivity) hd
  obtain ⟨W, hW, hsep⟩ := exists_separation hπ
    (fun π' h' => (abs_D_le_iff hm _ _ _).mp (hmax π' h')) hD
  -- angles in `[0, 2π)`
  obtain ⟨θ₀, hθ₀, hpt⟩ : ∃ θ₀ : ι → ℝ, (∀ i, θ₀ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      ∀ i, pt (θ₀ i) = pt (φ i) := by
    refine ⟨fun i => toIcoMod Real.two_pi_pos 0 (φ i), fun i => ?_, fun i => ?_⟩
    · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (φ i)
    · have h : toIcoMod Real.two_pi_pos 0 (φ i) =
          φ i - (toIcoDiv Real.two_pi_pos 0 (φ i) : ℝ) * (2 * Real.pi) := by
        rw [toIcoMod, zsmul_eq_mul]
      ext k
      fin_cases k
      · change Real.sin (toIcoMod Real.two_pi_pos 0 (φ i)) = Real.sin (φ i)
        rw [h, Real.sin_sub_int_mul_two_pi]
      · change Real.cos (toIcoMod Real.two_pi_pos 0 (φ i)) = Real.cos (φ i)
        rw [h, Real.cos_sub_int_mul_two_pi]
  -- sort by angle, then by the tilt of the group, then by the group
  let e₀ : Fin (3 * m) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let key : Fin (3 * m) → ℝ ×ₗ (ℝ ×ₗ Fin 3) := fun j =>
    toLex (θ₀ (e₀ j), toLex (tilt (W (π (e₀ j))) (θ₀ (e₀ j)), π (e₀ j)))
  let e : Fin (3 * m) ≃ ι := (Tuple.sort key).trans e₀
  have hsort : ∀ i j : Fin (3 * m), i ≤ j →
      θ₀ (e i) < θ₀ (e j) ∨ θ₀ (e i) = θ₀ (e j) ∧
        toLex (tilt (W (π (e i))) (θ₀ (e i)), π (e i)) ≤
          toLex (tilt (W (π (e j))) (θ₀ (e j)), π (e j)) := by
    intro i j hij
    have h := Tuple.monotone_sort key hij
    exact Prod.Lex.toLex_le_toLex.mp h
  have hmono : Monotone fun j => θ₀ (e j) := fun i j hij => by
    rcases hsort i j hij with h | h
    exacts [h.le, h.1.le]
  have hno : NoAlternation (π ∘ e) := by
    refine no_alternation_of_angles hmono (fun i j => ?_) hW (fun i j => ?_) fun i j hij h => ?_
    · have h1 := (hθ₀ (e i)).1
      have h2 := (hθ₀ (e j)).2
      linarith
    · have := hsep (e i) (e j)
      simp only [Function.comp_apply] at this ⊢
      rwa [hpt, hpt]
    · rcases hsort i j hij.le with h' | h'
      · exact absurd h h'.ne
      · exact h'.2
  obtain ⟨p, q, hpq, hp, hq⟩ := two_arcs (by omega) hno
  rw [card_colour_comp e hπ] at hp hq
  exact ⟨e, fun j => θ₀ (e j), hmono, fun j => hθ₀ _, fun j => hpt _, p, q, hpq, hp, hq⟩

end MayerWobble
