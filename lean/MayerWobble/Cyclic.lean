/-
The combinatorial half of Proposition 6.2 of "The Wobble Bound for Mayer Partitions".

Points on a circle are listed in cyclic order by `Fin n` and coloured by the group they belong to.
If no two colours alternate `p q p q` around the circle, then at least two of the three colour
classes consist of consecutive positions.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat

namespace MayerWobble

open Finset

/-- `S` consists of `m` consecutive positions in the cyclic order of `Fin n`. -/
def IsArc {n : ℕ} (m : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ a < n, ∀ j : Fin n, j ∈ S ↔ ∃ t < m, j.val = (a + t) % n

/-- The positions with colour `p`. -/
def colour {n : ℕ} (χ : Fin n → Fin 3) (p : Fin 3) : Finset (Fin n) := univ.filter fun j => χ j = p

@[simp] lemma mem_colour {n : ℕ} {χ : Fin n → Fin 3} {p : Fin 3} {j : Fin n} :
    j ∈ colour χ p ↔ χ j = p := by simp [colour]

/-- No two colours alternate around the circle. -/
def NoAlternation {n : ℕ} (χ : Fin n → Fin 3) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l → χ i = χ k → χ j = χ l → χ i = χ j

/-- A set of positions that does not alternate with its complement is an arc. -/
lemma isArc_of_no_alternation {n : ℕ} (hn : 0 < n) (S : Finset (Fin n))
    (h1 : ∀ i j k l : Fin n, i < j → j < k → k < l → ¬(i ∈ S ∧ j ∉ S ∧ k ∈ S ∧ l ∉ S))
    (h2 : ∀ i j k l : Fin n, i < j → j < k → k < l → ¬(i ∉ S ∧ j ∈ S ∧ k ∉ S ∧ l ∈ S)) :
    ∃ m ≤ n, IsArc m S := by
  classical
  by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ S
  · by_cases hT : (Sᶜ : Finset (Fin n)).Nonempty
    · -- the complement is an interval `[a, b]` not containing 0
      obtain ⟨a, ha, hamin⟩ := (Sᶜ).exists_min_image id hT
      obtain ⟨b, hb, hbmax⟩ := (Sᶜ).exists_max_image id hT
      simp only [mem_compl, id] at ha hb hamin hbmax
      have hab : a ≤ b := hamin b hb
      have h0a : (⟨0, hn⟩ : Fin n) < a := by
        rcases Nat.eq_zero_or_pos a.val with h | h
        · exact absurd (by rwa [show a = ⟨0, hn⟩ from Fin.ext h] at ha) (not_not.mpr h0)
        · exact h
      have hS : ∀ j : Fin n, j ∈ S ↔ j < a ∨ b < j := by
        intro j
        constructor
        · intro hj
          by_contra hc
          push Not at hc
          have hja : a < j := lt_of_le_of_ne hc.1 fun h => ha (h ▸ hj)
          have hjb : j < b := lt_of_le_of_ne hc.2 fun h => hb (h ▸ hj)
          exact h1 _ a j b h0a hja hjb ⟨h0, ha, hj, hb⟩
        · intro hj
          by_contra hc
          rcases hj with hj | hj
          · exact absurd (hamin j hc) (not_le.mpr hj)
          · exact absurd (hbmax j hc) (not_le.mpr hj)
      have han := a.isLt
      have hbn := b.isLt
      have h0a' : 0 < a.val := h0a
      have hab' : a.val ≤ b.val := hab
      refine ⟨n - (b.val - a.val + 1), by omega, (b.val + 1) % n, Nat.mod_lt _ hn, fun j => ?_⟩
      have hjn := j.isLt
      rw [hS, Fin.lt_def, Fin.lt_def]
      constructor
      · rintro (hj | hj)
        · refine ⟨n - 1 - b.val + j.val, by omega, ?_⟩
          rw [Nat.mod_add_mod, show b.val + 1 + (n - 1 - b.val + j.val) = j.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hjn]
        · refine ⟨j.val - b.val - 1, by omega, ?_⟩
          rw [Nat.mod_add_mod, show b.val + 1 + (j.val - b.val - 1) = j.val by omega,
            Nat.mod_eq_of_lt hjn]
      · rintro ⟨t, ht, hj⟩
        rw [Nat.mod_add_mod] at hj
        rcases Nat.lt_or_ge (b.val + 1 + t) n with h | h
        · rw [Nat.mod_eq_of_lt h] at hj; omega
        · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hj; omega
    · -- everything is in `S`
      have hS : ∀ j : Fin n, j ∈ S := by
        intro j
        by_contra hj
        exact hT ⟨j, by simpa using hj⟩
      refine ⟨n, le_rfl, 0, hn, fun j => ⟨fun _ => ⟨j.val, j.isLt, ?_⟩, fun _ => hS j⟩⟩
      rw [zero_add, Nat.mod_eq_of_lt j.isLt]
  · by_cases hT : S.Nonempty
    · obtain ⟨a, ha, hamin⟩ := S.exists_min_image id hT
      obtain ⟨b, hb, hbmax⟩ := S.exists_max_image id hT
      simp only [id] at hamin hbmax
      have hab : a ≤ b := hamin b hb
      have h0a : (⟨0, hn⟩ : Fin n) < a := by
        rcases Nat.eq_zero_or_pos a.val with h | h
        · exact absurd (by rwa [show a = ⟨0, hn⟩ from Fin.ext h] at ha) h0
        · exact h
      have hS : ∀ j : Fin n, j ∈ S ↔ a ≤ j ∧ j ≤ b := by
        intro j
        constructor
        · exact fun hj => ⟨hamin j hj, hbmax j hj⟩
        · rintro ⟨hj1, hj2⟩
          by_contra hc
          have hja : a < j := lt_of_le_of_ne hj1 fun h => hc (h ▸ ha)
          have hjb : j < b := lt_of_le_of_ne hj2 fun h => hc (h ▸ hb)
          exact h2 _ a j b h0a hja hjb ⟨h0, ha, hc, hb⟩
      have han := a.isLt
      have hbn := b.isLt
      have hab' : a.val ≤ b.val := hab
      refine ⟨b.val - a.val + 1, by omega, a.val, han, fun j => ?_⟩
      have hjn := j.isLt
      rw [hS, Fin.le_def, Fin.le_def]
      constructor
      · rintro ⟨hj1, hj2⟩
        exact ⟨j.val - a.val, by omega, by
          rw [show a.val + (j.val - a.val) = j.val by omega, Nat.mod_eq_of_lt hjn]⟩
      · rintro ⟨t, ht, hj⟩
        rw [Nat.mod_eq_of_lt (by omega)] at hj
        omega
    · refine ⟨0, Nat.zero_le _, 0, hn, fun j => ⟨fun hj => absurd ⟨j, hj⟩ hT, ?_⟩⟩
      rintro ⟨t, ht, -⟩
      exact absurd ht (Nat.not_lt_zero t)

/-- An arc of `m ≤ n` positions has `m` elements. -/
lemma card_of_isArc {n m : ℕ} (hm : m ≤ n) {S : Finset (Fin n)} (h : IsArc m S) :
    S.card = m := by
  obtain ⟨a, ha, h⟩ := h
  have hn : 0 < n := Nat.pos_of_ne_zero (by omega)
  have : S = (univ : Finset (Fin m)).image
      fun t => (⟨(a + t.val) % n, Nat.mod_lt _ hn⟩ : Fin n) := by
    ext j
    rw [h j]
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, hj⟩
      exact ⟨⟨t, ht⟩, Fin.ext hj.symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨t.val, t.isLt, (congrArg Fin.val ht).symm⟩
  rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
  intro s t hst
  have h' : (a + s.val) % n = (a + t.val) % n := congrArg Fin.val hst
  have hs := s.isLt
  have ht := t.isLt
  apply Fin.ext
  have e : ∀ x < n, (a + x) % n = if a + x < n then a + x else a + x - n := by
    intro x hx
    split_ifs with hc
    · exact Nat.mod_eq_of_lt hc
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e _ (by omega), e _ (by omega)] at h'
  split_ifs at h' <;> omega

/-- If the class `p` is not an arc, its points separate the other two colours: one lies between two
points of `p`, the other outside them. -/
lemma split_of_not_isArc {n : ℕ} (hn : 0 < n) {χ : Fin n → Fin 3} (hχ : NoAlternation χ)
    {p : Fin 3} (hp : ¬∃ m ≤ n, IsArc m (colour χ p)) :
    ∃ x x' y y' : Fin n, x < x' ∧ χ x = p ∧ χ x' = p ∧ χ y ≠ p ∧ χ y' ≠ p ∧ χ y ≠ χ y' ∧
      (x < y ∧ y < x') ∧ (y' < x ∨ x' < y') ∧
      (∀ z, χ z = χ y → x < z ∧ z < x') ∧ (∀ z, χ z = χ y' → z < x ∨ x' < z) := by
  have key : ∀ x x' y y' : Fin n, χ x = p → χ x' = p → χ y ≠ p → χ y' ≠ p →
      (x < y ∧ y < x') → (y' < x ∨ x' < y') →
      ∃ x x' y y' : Fin n, x < x' ∧ χ x = p ∧ χ x' = p ∧ χ y ≠ p ∧ χ y' ≠ p ∧ χ y ≠ χ y' ∧
        (x < y ∧ y < x') ∧ (y' < x ∨ x' < y') ∧
        (∀ z, χ z = χ y → x < z ∧ z < x') ∧ (∀ z, χ z = χ y' → z < x ∨ x' < z) := by
    intro x x' y y' hx hx' hy hy' hin hout
    have ne : ∀ {z w : Fin n}, χ z = p → χ w ≠ p → z ≠ w := fun h h' e => h' (e ▸ h)
    -- nothing of the colour of `y` lies outside, nothing of the colour of `y'` inside
    have h1 : ∀ z, χ z = χ y → x < z ∧ z < x' := by
      intro z hz
      have hzx : x ≠ z := ne hx (hz ▸ hy)
      have hzx' : x' ≠ z := ne hx' (hz ▸ hy)
      by_contra hc
      rcases lt_or_gt_of_ne hzx with h | h
      · have h' : x' < z := lt_of_le_of_ne (not_lt.mp fun h' => hc ⟨h, h'⟩) hzx'
        exact hy ((hχ x y x' z hin.1 hin.2 h' (hx.trans hx'.symm) hz.symm).symm.trans hx)
      · exact hy (hz.symm.trans
          ((hχ z x y x' h hin.1 hin.2 hz (hx.trans hx'.symm)).trans hx))
    have h2 : ∀ z, χ z = χ y' → z < x ∨ x' < z := by
      intro z hz
      have hzx : x ≠ z := ne hx (hz ▸ hy')
      have hzx' : x' ≠ z := ne hx' (hz ▸ hy')
      by_contra hc
      push Not at hc
      have h3 : x < z := lt_of_le_of_ne hc.1 hzx
      have h4 : z < x' := lt_of_le_of_ne hc.2 hzx'.symm
      rcases hout with h | h
      · exact hy' ((hχ y' x z x' h h3 h4 hz.symm (hx.trans hx'.symm)).trans hx)
      · exact hy' ((hz.symm.trans
          (hχ x z x' y' h3 h4 h (hx.trans hx'.symm) hz).symm).trans hx)
    refine ⟨x, x', y, y', hin.1.trans hin.2, hx, hx', hy, hy', ?_, hin, hout, h1, h2⟩
    intro e
    have := h1 y' e.symm
    rcases hout with h | h
    · exact lt_asymm h this.1
    · exact lt_asymm h this.2
  by_contra hcon
  refine hp (isArc_of_no_alternation hn _ ?_ ?_)
  · rintro i j k l hij hjk hkl ⟨hi, hj, hk, hl⟩
    rw [mem_colour] at hi hj hk hl
    exact hcon (key i k j l hi hk hj hl ⟨hij, hjk⟩ (Or.inr hkl))
  · rintro i j k l hij hjk hkl ⟨hi, hj, hk, hl⟩
    rw [mem_colour] at hi hj hk hl
    exact hcon (key j l k i hj hl hk hi ⟨hjk, hkl⟩ (Or.inl hij))

/-- Of two different colours, at least one is an arc. -/
lemma isArc_or_isArc {n : ℕ} (hn : 0 < n) {χ : Fin n → Fin 3} (hχ : NoAlternation χ)
    {p q : Fin 3} (hpq : p ≠ q) :
    (∃ m ≤ n, IsArc m (colour χ p)) ∨ ∃ m ≤ n, IsArc m (colour χ q) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, x', y, y', hxx, hx, hx', hy, hy', hyy, hin, hout, h1, h2⟩ :=
    split_of_not_isArc hn hχ (p := p) (by push Not; exact hcon.1)
  obtain ⟨u, u', w, w', huu, hu, hu', hw, hw', hww, hin', hout', h3, h4⟩ :=
    split_of_not_isArc hn hχ (p := q) (by push Not; exact hcon.2)
  have three : ∀ a b c : Fin 3, a ≠ b → c ≠ a → ∀ d, d ≠ a → d ≠ c → (b = c ∨ b = d) := by decide
  -- the colour of `y` or of `y'` is `q`
  rcases three p q (χ y) hpq hy (χ y') hy' hyy.symm with hq | hq
  · -- `q` lies between `x` and `x'`
    have a1 := h1 u (hu.trans hq)
    have a2 := h1 u' (hu'.trans hq)
    rcases three q p (χ w) hpq.symm hw (χ w') hw' hww.symm with hp | hp
    · exact absurd (h3 x (hx.trans hp)).1 (not_lt.mpr a1.1.le)
    · -- the third colour is inside `(u, u')`, hence inside `(x, x')`
      have hc : χ w = χ y' := by
        have : ∀ a b c d : Fin 3, a ≠ b → c ≠ b → c ≠ a → d ≠ a → d ≠ b → c = d := by decide
        exact this p q (χ w) (χ y') hpq hw (hp ▸ hww) hy' (hq ▸ hyy.symm)
      rcases h2 w hc with h | h
      · exact lt_asymm h (a1.1.trans hin'.1)
      · exact lt_asymm h (hin'.2.trans a2.2)
  · -- `q` lies outside `(x, x')`, the third colour inside
    have a1 := h2 u (hu.trans hq)
    have a2 := h2 u' (hu'.trans hq)
    rcases three q p (χ w) hpq.symm hw (χ w') hw' hww.symm with hp | hp
    · -- `p` lies inside `(u, u')`, so the third colour does too
      have b1 := h3 x (hx.trans hp)
      have b2 := h3 x' (hx'.trans hp)
      have hc : χ y = χ w' := by
        have : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide
        exact this p q (χ y) (χ w') hpq hy (hq ▸ hyy) (hp ▸ hww.symm) hw'
      rcases h4 y hc with h | h
      · exact lt_asymm h (b1.1.trans hin.1)
      · exact lt_asymm h (hin.2.trans b2.2)
    · have hc : χ w = χ y := by
        have : ∀ a b c d : Fin 3, a ≠ b → c ≠ b → c ≠ a → d ≠ a → d ≠ b → c = d := by decide
        exact this p q (χ w) (χ y) hpq hw (hp ▸ hww) hy (hq ▸ hyy)
      have c1 := h1 w hc
      have d1 := h4 x (hx.trans hp)
      have d2 := h4 x' (hx'.trans hp)
      rcases a1 with h | h
      · rcases d1 with h' | h'
        · exact lt_asymm h h'
        · rcases a2 with g | g
          · exact lt_asymm (c1.1.trans hin'.2) g
          · exact lt_asymm (hxx.trans g) h'
      · exact lt_asymm (c1.2.trans h) hin'.1

/-- **Proposition 6.2, the combinatorial half.** If no two colours alternate, two of the three
colour classes are arcs. -/
theorem two_arcs {n : ℕ} (hn : 0 < n) {χ : Fin n → Fin 3} (hχ : NoAlternation χ) :
    ∃ p q : Fin 3, p ≠ q ∧ IsArc (colour χ p).card (colour χ p) ∧
      IsArc (colour χ q).card (colour χ q) := by
  have up : ∀ {p}, (∃ m ≤ n, IsArc m (colour χ p)) → IsArc (colour χ p).card (colour χ p) := by
    rintro p ⟨m, hm, h⟩
    rwa [card_of_isArc hm h]
  by_cases h0 : ∃ m ≤ n, IsArc m (colour χ 0)
  · rcases isArc_or_isArc hn hχ (show (1 : Fin 3) ≠ 2 by decide) with h | h
    · exact ⟨0, 1, by decide, up h0, up h⟩
    · exact ⟨0, 2, by decide, up h0, up h⟩
  · exact ⟨1, 2, by decide, up ((isArc_or_isArc hn hχ (by decide)).resolve_left h0),
      up ((isArc_or_isArc hn hχ (by decide)).resolve_left h0)⟩

end MayerWobble
