/-
The weights of the 26-dimensional module of a Lie algebra of type `F₄`, used in the proofs of Lemma
11.1 and Corollary 11.8 of "Eiconal Algebras in Dimension Twenty-Six": the part about finite sets of
integer vectors.

A weight is written as the vector `v` in `ℤ⁴` of its pairings with the coroots of the short roots
`e₁, …, e₄`. In these coordinates the roots are the vectors of `IsF4Root`, and the set of the
weights of a module is closed under root strings. Such a set that contains a nonzero vector contains
the 24 short roots, and if it has at most 26 elements, then it contains nothing else but `0`.
-/
import F4Rigidity.Coordinates

namespace F4Rigidity

open Finset

/-- A finite set of integer vectors is closed under the root strings of `F₄`: for `v` in the set and
a root `a` the number `n = 2 v·a / a·a` is an integer, and `v - i a` is in the set for
`0 ≤ i ≤ n`. -/
def StringClosed (S : Finset (Fin 4 → ℤ)) : Prop :=
  ∀ v ∈ S, ∀ a ∈ f4Roots, ∃ n : ℤ, n * ∑ k, a k ^ 2 = 2 * ∑ k, v k * a k ∧
    ∀ i : ℕ, (i : ℤ) ≤ n → (fun k => v k - i * a k) ∈ S

/-- The 24 short roots `±e_i` and `½(±e₁ ± e₂ ± e₃ ± e₄)`, multiplied by 2. -/
def shortRoots : Finset (Fin 4 → ℤ) := f4Roots.filter fun v => ∑ k, v k ^ 2 = 4

lemma card_shortRoots : shortRoots.card = 24 := by decide +kernel

private lemma sum_sq_pos : ∀ v ∈ f4Roots, 0 < ∑ i, v i ^ 2 := by decide +kernel

private lemma neg_mem : ∀ v ∈ f4Roots, (fun k => -v k) ∈ f4Roots := by decide +kernel

private lemma two_mem : ∀ k, (fun j => if j = k then 2 else 0 : Fin 4 → ℤ) ∈ f4Roots := by
  decide +kernel

private lemma diff_mem : ∀ i j, i ≠ j →
    (fun l => (if l = i then 2 else 0) - (if l = j then 2 else 0) : Fin 4 → ℤ) ∈ f4Roots ∧
    ∑ l, ((if l = i then 2 else 0) - (if l = j then 2 else 0) : ℤ) ^ 2 = 8 := by
  decide +kernel

private lemma add_mem : ∀ i j, i ≠ j →
    (fun l => (if l = i then 2 else 0) + (if l = j then 2 else 0) : Fin 4 → ℤ) ∈ f4Roots ∧
    ∑ l, ((if l = i then 2 else 0) + (if l = j then 2 else 0) : ℤ) ^ 2 = 8 := by
  decide +kernel

/-- The reflection of `v` in the root `a`. -/
def refl (a v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun k => v k - (2 * ∑ l, v l * a l) / (∑ l, a l ^ 2) * a k

/-- The first of two roots whose reflections carry the short root `w` to `e₁`. -/
private def stepA (w : Fin 4 → ℤ) : Fin 4 → ℤ :=
  if w 0 < 0 then ![2, 0, 0, 0] else if w 0 = 2 then ![0, 2, 0, 0] else
    ![w 0 - 2, w 1, w 2, w 3]

/-- The second of two roots whose reflections carry the short root `w` to `e₁`. -/
private def stepB (w : Fin 4 → ℤ) : Fin 4 → ℤ := if w 0 = -1 then w else ![0, 2, 0, 0]

/-- For a long root `w = ±e_i ± e_j` with `i < j`, the short root `±e_i`. -/
private def stepC (w : Fin 4 → ℤ) : Fin 4 → ℤ := fun j => if ∀ i < j, w i = 0 then w j else 0

private lemma steps : ∀ w ∈ shortRoots, IsF4Root (stepA w) ∧ IsF4Root (stepB w) ∧
    refl (stepB w) (refl (stepA w) w) = (fun j => if j = 0 then 2 else 0) ∧
    refl (stepA w) (refl (stepB w) fun j => if j = 0 then 2 else 0) = w := by decide +kernel

private lemma to_first (w : Fin 4 → ℤ) (hw : w ∈ shortRoots) : ∃ a ∈ f4Roots, ∃ b ∈ f4Roots,
    refl b (refl a w) = fun j => if j = 0 then 2 else 0 :=
  ⟨_, mem_f4Roots.2 (steps w hw).1, _, mem_f4Roots.2 (steps w hw).2.1, (steps w hw).2.2.1⟩

private lemma from_first (w : Fin 4 → ℤ) (hw : w ∈ shortRoots) : ∃ a ∈ f4Roots, ∃ b ∈ f4Roots,
    refl b (refl a fun j => if j = 0 then 2 else 0) = w :=
  ⟨_, mem_f4Roots.2 (steps w hw).2.1, _, mem_f4Roots.2 (steps w hw).1, (steps w hw).2.2.2⟩

private lemma long_step' : ∀ w ∈ f4Roots, ∑ k, w k ^ 2 ≠ 4 → IsF4Root (stepC w) ∧ w ≠ stepC w ∧
    2 * ∑ k, w k * stepC w k = 2 * ∑ k, stepC w k ^ 2 := by decide +kernel

private lemma long_step (w : Fin 4 → ℤ) (hw : w ∈ f4Roots) (h : w ∉ shortRoots) :
    ∃ b ∈ f4Roots, w ≠ b ∧ 2 * ∑ k, w k * b k = 2 * ∑ k, b k ^ 2 :=
  have h1 := long_step' w hw fun h2 => h (mem_filter.2 ⟨hw, h2⟩)
  ⟨_, mem_f4Roots.2 h1.1, h1.2⟩

private lemma mem_shortRoots {v : Fin 4 → ℤ} :
    v ∈ shortRoots ↔ IsF4Root v ∧ ∑ k, v k ^ 2 = 4 := by rw [shortRoots, mem_filter, mem_f4Roots]

private lemma flip_short' : ∀ w ∈ shortRoots, ∀ k,
    IsF4Root (fun l => if l = k then -w l else w l) ∧
      ∑ l, (if l = k then -w l else w l) ^ 2 = 4 := by decide +kernel

private lemma flip_short (w : Fin 4 → ℤ) (hw : w ∈ shortRoots) (k : Fin 4) :
    (fun l => if l = k then -w l else w l) ∈ shortRoots := mem_shortRoots.2 (flip_short' w hw k)

private lemma swap_short' : ∀ w ∈ shortRoots, ∀ i j,
    IsF4Root (fun l => w (Equiv.swap i j l)) ∧ ∑ l, w (Equiv.swap i j l) ^ 2 = 4 := by
  decide +kernel

private lemma swap_short (w : Fin 4 → ℤ) (hw : w ∈ shortRoots) (i j : Fin 4) :
    (fun l => w (Equiv.swap i j l)) ∈ shortRoots := mem_shortRoots.2 (swap_short' w hw i j)

variable {S : Finset (Fin 4 → ℤ)} (hS : StringClosed S)

include hS

/-- The set is closed under the reflections. -/
lemma StringClosed.sub_mem {v a : Fin 4 → ℤ} (hv : v ∈ S) (ha : a ∈ f4Roots) {n : ℤ}
    (hn : n * ∑ k, a k ^ 2 = 2 * ∑ k, v k * a k) : (fun k => v k - n * a k) ∈ S := by
  have h0 := sum_sq_pos a ha
  rcases le_total 0 n with h | h
  · obtain ⟨m, hm, h1⟩ := hS v hv a ha
    have h2 : m = n := mul_right_cancel₀ h0.ne' (hm.trans hn.symm)
    have h3 := h1 n.toNat (by omega)
    rwa [Int.toNat_of_nonneg h] at h3
  · obtain ⟨m, hm, h1⟩ := hS v hv _ (neg_mem a ha)
    simp only [neg_sq, mul_neg, sum_neg_distrib] at hm
    have h2 : m = -n := mul_right_cancel₀ h0.ne' (by linear_combination hm + hn)
    have h3 := h1 (-n).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at h3
    convert! h3 using 2
    ring

lemma StringClosed.refl_mem {v a : Fin 4 → ℤ} (hv : v ∈ S) (ha : a ∈ f4Roots) :
    refl a v ∈ S := by
  obtain ⟨n, hn, -⟩ := hS v hv a ha
  have h := hS.sub_mem hv ha hn
  change (fun k => v k - (2 * ∑ l, v l * a l) / (∑ l, a l ^ 2) * a k) ∈ S
  rw [← hn, Int.mul_ediv_cancel _ (sum_sq_pos a ha).ne']
  exact h

lemma StringClosed.flip_mem {v : Fin 4 → ℤ} (hv : v ∈ S) (k : Fin 4) :
    (fun l => if l = k then -v l else v l) ∈ S := by
  have h := hS.sub_mem hv (two_mem k) (n := v k) (by simp [ite_pow]; ring)
  convert! h using 2 with l
  split_ifs with hl
  · subst hl; ring
  · ring

lemma StringClosed.even {v : Fin 4 → ℤ} (hv : v ∈ S) {i j : Fin 4} (hij : i ≠ j) :
    ∃ n, 2 * n = v i + v j := by
  obtain ⟨n, hn, -⟩ := hS v hv _ (add_mem i j hij).1
  rw [(add_mem i j hij).2] at hn
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at hn
  exact ⟨n, by linarith⟩

lemma StringClosed.swap_mem {v : Fin 4 → ℤ} (hv : v ∈ S) {i j : Fin 4} (hij : i ≠ j) :
    (fun l => v (Equiv.swap i j l)) ∈ S := by
  obtain ⟨n, hn, -⟩ := hS v hv _ (diff_mem i j hij).1
  have h := hS.sub_mem hv (diff_mem i j hij).1 hn
  rw [(diff_mem i j hij).2] at hn
  simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true] at hn
  convert! h using 2 with l
  by_cases h1 : l = i
  · subst h1
    simp only [Equiv.swap_apply_left, ite_true, ite_eq_right hij]
    linarith
  · by_cases h2 : l = j
    · subst h2
      simp only [Equiv.swap_apply_right, ite_true, ite_eq_right h1]
      linarith
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

/-- A set that is closed under root strings and contains a nonzero vector contains a short root: a
nonzero vector of minimal length in it is one. -/
lemma StringClosed.exists_short {v : Fin 4 → ℤ} (hv : v ∈ S) (h0 : v ≠ 0) :
    ∃ w ∈ S, w ∈ shortRoots := by
  classical
  obtain ⟨w, hw, hmin⟩ := exists_min_image (S.filter fun v => v ≠ 0) (fun v => ∑ k, v k ^ 2)
    ⟨v, mem_filter.2 ⟨hv, h0⟩⟩
  obtain ⟨hw, hw0⟩ := mem_filter.1 hw
  have key : ∀ a ∈ f4Roots, ∀ n : ℤ, n * ∑ k, a k ^ 2 = 2 * ∑ k, w k * a k → 2 ≤ n → w = a := by
    intro a ha n hn h2
    by_contra hne
    obtain ⟨m, hm, h1⟩ := hS w hw a ha
    have h3 : m = n := mul_right_cancel₀ (sum_sq_pos a ha).ne' (hm.trans hn.symm)
    have h4 := h1 1 (by rw [h3]; push_cast; omega)
    have h5 := hmin _ (mem_filter.2 ⟨h4, fun h => hne (funext fun k => by
      have := congrFun h k
      simp only [Nat.cast_one, one_mul, Pi.zero_apply] at this
      omega)⟩)
    have h6 : ∑ k, (w k - ((1 : ℕ) : ℤ) * a k) ^ 2 =
        ∑ k, w k ^ 2 - 2 * ∑ k, w k * a k + ∑ k, a k ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by push_cast; ring
    rw [h6, ← hn] at h5
    nlinarith [sum_sq_pos a ha]
  have hroot : w ∈ f4Roots := by
    by_contra hnr
    have h1 : ∀ k, w k ≤ 1 := fun k => by
      by_contra h
      exact hnr (key _ (two_mem k) (w k) (by simp [ite_pow]; ring) (by omega) ▸ two_mem k)
    have h2 : ∀ k, -1 ≤ w k := fun k => by
      by_contra h
      exact hnr (key _ (neg_mem _ (two_mem k)) (-w k) (by simp [ite_pow]; ring) (by omega) ▸
        neg_mem _ (two_mem k))
    obtain ⟨p, hp⟩ := hS.even hw (i := 0) (j := 1) (by decide)
    obtain ⟨q, hq⟩ := hS.even hw (i := 0) (j := 2) (by decide)
    obtain ⟨r, hr⟩ := hS.even hw (i := 0) (j := 3) (by decide)
    have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
    have b0 := h2 0; have b1 := h2 1; have b2 := h2 2; have b3 := h2 3
    by_cases h3 : w 0 = 0
    · exact hw0 (funext fun k => by
        rw [Pi.zero_apply]
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega)
    · refine hnr (mem_f4Roots.2 (Or.inr fun k => ?_))
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  refine ⟨w, hw, ?_⟩
  by_contra hns
  obtain ⟨b, hb, hne, h⟩ := long_step w hroot hns
  exact hne (key b hb 2 h.symm le_rfl)

/-- A set that is closed under root strings and contains a nonzero vector contains all short
roots. -/
theorem StringClosed.short_subset {v : Fin 4 → ℤ} (hv : v ∈ S) (h0 : v ≠ 0) :
    shortRoots ⊆ S := by
  obtain ⟨w, hw, hws⟩ := hS.exists_short hv h0
  obtain ⟨a, ha, b, hb, h1⟩ := to_first w hws
  have h2 := hS.refl_mem (hS.refl_mem hw ha) hb
  rw [h1] at h2
  intro u hu
  obtain ⟨c, hc, d, hd, h3⟩ := from_first u hu
  rw [← h3]
  exact hS.refl_mem (hS.refl_mem h2 hc) hd

/-- A set with at most 26 elements that is closed under root strings contains only `0` and short
roots. -/
theorem StringClosed.eq_zero_or_short (hc : S.card ≤ 26) {v : Fin 4 → ℤ} (hv : v ∈ S) :
    v = 0 ∨ v ∈ shortRoots := by
  classical
  by_contra! h
  obtain ⟨h0, hs⟩ := h
  have hsub := hS.short_subset hv h0
  -- three elements outside of the short roots
  suffices H : ∃ a b, a ∈ S ∧ b ∈ S ∧ a ∉ shortRoots ∧ b ∉ shortRoots ∧ v ≠ a ∧ v ≠ b ∧ a ≠ b by
    obtain ⟨a, b, ha, hb, ha', hb', h1, h2, h3⟩ := H
    have h4 : ({v, a, b} : Finset (Fin 4 → ℤ)).card = 3 := card_eq_three.2
      ⟨v, a, b, h1, h2, h3, rfl⟩
    have h5 : Disjoint shortRoots ({v, a, b} : Finset (Fin 4 → ℤ)) := by
      rw [disjoint_right]
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h6 : shortRoots ∪ {v, a, b} ⊆ S := by
      refine union_subset hsub fun x hx => ?_
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h7 := card_le_card h6
    rw [card_union_of_disjoint h5, h4, card_shortRoots] at h7
    omega
  have hflip : ∀ k, (fun l => if l = k then -v l else v l) ∉ shortRoots := fun k h => hs (by
    convert! flip_short _ h k using 2 with l
    split_ifs <;> simp)
  have hswap : ∀ i j, (fun l => v (Equiv.swap i j l)) ∉ shortRoots := fun i j h => hs (by
    convert! swap_short _ h i j using 2 with l
    simp)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  rw [Pi.zero_apply] at hi
  by_cases h1 : ∃ j, j ≠ i ∧ v j ≠ 0
  · obtain ⟨j, hj, hj0⟩ := h1
    refine ⟨_, _, hS.flip_mem hv i, hS.flip_mem hv j, hflip i, hflip j, fun h => ?_, fun h => ?_,
      fun h => ?_⟩
    · have := congrFun h i
      simp only [ite_true] at this
      omega
    · have := congrFun h j
      simp only [ite_true] at this
      omega
    · have := congrFun h i
      simp only [ite_true, ite_eq_right hj.symm] at this
      omega
  · push Not at h1
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne i
    refine ⟨_, _, hS.flip_mem hv i, hS.swap_mem hv hj.symm, hflip i, hswap i j, fun h => ?_,
      fun h => ?_, fun h => ?_⟩
    · have := congrFun h i
      simp only [ite_true] at this
      omega
    · have := congrFun h i
      rw [Equiv.swap_apply_left, h1 j hj] at this
      exact hi this
    · have := congrFun h i
      simp only [ite_true] at this
      rw [Equiv.swap_apply_left, h1 j hj] at this
      omega

end F4Rigidity
