/-
"The Triple Coincidence at c = 26": Theorem 8.2, the orbit of `ρ` under the Weyl group of `F₄`.

The sum in the proof of Theorem 8.2 runs over the Weyl group `W` of `F₄`, of order 1152.
`WeylNumerator` gives the vectors `wρ` and the signs of `w` as an explicit list `weylOrbit`. This
file checks the list. It contains `ρ` with the sign `1` and it is closed under the four simple
reflections, which change the sign (`refl_mem_weylOrbit`). So it contains `wρ` with the sign of
`w` for every product `w` of simple reflections (`word_mem_weylOrbit`). Every entry is of this
form (`exists_word`), no vector occurs twice (`nodup_weylOrbit`), and there are 1152 entries
(`length_weylOrbit`). Hence the list is the orbit of `ρ`, and the sign of an entry is the sign of
`w`.

The closure under a reflection is an equality of two lists up to order. It is proved by comparing
two natural numbers whose digits count the entries of the lists (`perm_of_genW`).
-/
import TripleCoincidence.WeylNumeratorDigits

namespace TripleCoincidence

/-! ### Comparing two lists of vectors -/

/-- A code for the vectors in the box of size `11`. It is injective on this box. -/
def cw (v : Wt) : ℕ := (12167 * v.1 + 529 * v.2.1 + 23 * v.2.2.1 + v.2.2.2 + 139920).toNat

lemma cw_inj {u v : Wt} (hu : Box 11 u) (hv : Box 11 v) : cw u = cw v ↔ u = v := by
  obtain ⟨u1, u2, u3, u4⟩ := u
  obtain ⟨v1, v2, v3, v4⟩ := v
  simp only [Box, cw, Prod.mk.injEq] at *
  constructor
  · intro h
    have h1 : u1 = v1 := by omega
    have h2 : u2 = v2 := by omega
    have h3 : u3 = v3 := by omega
    exact ⟨h1, h2, h3, by omega⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- The number `∑ 1024 ^ cw v` of a list of vectors. -/
def genW (X : List Wt) : ℕ := (X.map fun v => 1024 ^ cw v).sum

lemma count_eq_digit {X : List Wt} (hX : ∀ v ∈ X, Box 11 v) (hl : X.length < 1024) {u : Wt}
    (hu : Box 11 u) : X.count u = digit 1024 (genW X) (cw u) := by
  have h := digit_sum (X.map cw) (by rwa [List.length_map]) (cw u)
  rw [List.map_map] at h
  rw [genW, show (fun v => 1024 ^ cw v) = (fun x => 1024 ^ x) ∘ cw from rfl, h]
  simp only [List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro v hv
  simp [cw_inj (hX v hv) hu]

/-- Two lists of fewer than 1024 vectors in the box of size `11` with the same number are equal
up to order. -/
lemma perm_of_genW {X Y : List Wt} (hX : ∀ v ∈ X, Box 11 v) (hY : ∀ v ∈ Y, Box 11 v)
    (hXl : X.length < 1024) (hYl : Y.length < 1024) (h : genW X = genW Y) : X.Perm Y := by
  rw [List.perm_iff_count]
  intro u
  by_cases hu : Box 11 u
  · rw [count_eq_digit hX hXl hu, count_eq_digit hY hYl hu, h]
  · rw [List.count_eq_zero_of_not_mem fun hm => hu (hX u hm),
      List.count_eq_zero_of_not_mem fun hm => hu (hY u hm)]

/-! ### The list is the orbit -/

set_option maxRecDepth 100000 in
/-- The list has 1152 entries, the order of the Weyl group of `F₄`. -/
theorem length_weylOrbit : weylOrbit.length = 1152 := by decide +kernel

set_option maxRecDepth 100000 in
theorem rho_mem_weylOrbit : (rho, 1) ∈ weylOrbit := by decide +kernel

set_option maxRecDepth 100000 in
/-- All signs in the list are `1` or `-1`. -/
theorem sign_weylOrbit : ∀ p ∈ weylOrbit, p.2 = 1 ∨ p.2 = -1 := by decide +kernel

set_option maxRecDepth 100000 in
lemma box_weylOrbit : ∀ p ∈ weylOrbit, Box 11 p.1 := by decide +kernel

/-- The place of a vector in the list `weylOrbit`, computed from the vector: the largest
absolute value of a coordinate gives the coset, the order of the absolute values gives the
permutation, and the signs of the coordinates give the change of sign. -/
def orbitIndex : Wt → ℕ
  | (a, b, c, d) =>
    384 * (if a.natAbs = 11 ∨ b.natAbs = 11 ∨ c.natAbs = 11 ∨ d.natAbs = 11 then 0
      else if a.natAbs = 9 ∨ b.natAbs = 9 ∨ c.natAbs = 9 ∨ d.natAbs = 9 then 1 else 2) +
    16 * (6 * ((if a.natAbs < b.natAbs then 1 else 0) + (if a.natAbs < c.natAbs then 1 else 0) +
        (if a.natAbs < d.natAbs then 1 else 0)) +
      2 * ((if b.natAbs < c.natAbs then 1 else 0) + (if b.natAbs < d.natAbs then 1 else 0)) +
      (if c.natAbs < d.natAbs then 1 else 0)) +
    ((if a < 0 then 8 else 0) + (if b < 0 then 4 else 0) + (if c < 0 then 2 else 0) +
      (if d < 0 then 1 else 0))

set_option maxRecDepth 100000 in
lemma orbitIndex_weylOrbit : (weylOrbit.map fun p => orbitIndex p.1) = List.range 1152 := by
  decide +kernel

/-- No vector occurs twice in the list. -/
theorem nodup_weylOrbit : (weylOrbit.map Prod.fst).Nodup := by
  have h : ((weylOrbit.map Prod.fst).map orbitIndex).Nodup := by
    rw [List.map_map, show orbitIndex ∘ Prod.fst = fun p : Wt × ℤ => orbitIndex p.1 from rfl,
      orbitIndex_weylOrbit]
    exact List.nodup_range
  exact List.Nodup.of_map orbitIndex h

/-! ### Closure under the simple reflections -/

lemma mem_evenOrbit {v : Wt} : v ∈ evenOrbit ↔ (v, 1) ∈ weylOrbit := by
  simp only [evenOrbit, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, ε⟩, ⟨hp, rfl⟩, rfl⟩; exact hp
  · exact fun h => ⟨(v, 1), ⟨h, rfl⟩, rfl⟩

lemma mem_oddOrbit {v : Wt} : v ∈ oddOrbit ↔ (v, -1) ∈ weylOrbit := by
  simp only [oddOrbit, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, ε⟩, ⟨hp, rfl⟩, rfl⟩; exact hp
  · exact fun h => ⟨(v, -1), ⟨h, rfl⟩, rfl⟩

set_option maxRecDepth 100000 in
lemma length_evenOrbit : evenOrbit.length = 576 := by decide +kernel

set_option maxRecDepth 100000 in
lemma length_oddOrbit : oddOrbit.length = 576 := by decide +kernel

set_option maxRecDepth 100000 in
lemma box_refl_evenOrbit : ∀ i, ∀ v ∈ evenOrbit, Box 11 (refl i v) := by decide +kernel

set_option maxRecDepth 100000 in
lemma genW_refl_evenOrbit : ∀ i, genW (evenOrbit.map (refl i)) = genW oddOrbit := by
  decide +kernel

/-- A simple reflection maps the vectors of sign `1` onto the vectors of sign `-1`. -/
theorem refl_evenOrbit (i : Fin 4) : (evenOrbit.map (refl i)).Perm oddOrbit := by
  refine perm_of_genW (fun v hv => ?_) (fun v hv => box_weylOrbit _ (mem_oddOrbit.1 hv))
    (by rw [List.length_map, length_evenOrbit]; norm_num) (by rw [length_oddOrbit]; norm_num)
    (genW_refl_evenOrbit i)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
  exact box_refl_evenOrbit i u hu

set_option maxRecDepth 100000 in
/-- The vectors of the list are weights: `2 (v, αᵢ) / (αᵢ, αᵢ)` is an integer. -/
lemma dvd_weylOrbit :
    ∀ p ∈ weylOrbit, ∀ i, wdot (simple i) (simple i) ∣ 2 * wdot p.1 (simple i) := by
  decide +kernel

/-- A simple reflection is an involution on the weights. -/
lemma refl_refl (i : Fin 4) {v : Wt} (h : wdot (simple i) (simple i) ∣ 2 * wdot v (simple i)) :
    refl i (refl i v) = v := by
  obtain ⟨a, b, c, d⟩ := v
  fin_cases i <;> simp [refl, wdot, simple] at h ⊢ <;> omega

/-- The list is closed under the simple reflections, and a reflection changes the sign. -/
theorem refl_mem_weylOrbit {p : Wt × ℤ} (hp : p ∈ weylOrbit) (i : Fin 4) :
    (refl i p.1, -p.2) ∈ weylOrbit := by
  obtain ⟨v, ε⟩ := p
  rcases sign_weylOrbit _ hp with h | h
  · simp only at h
    subst h
    exact mem_oddOrbit.1 ((refl_evenOrbit i).mem_iff.1 (List.mem_map_of_mem (mem_evenOrbit.2 hp)))
  · simp only at h
    subst h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ((refl_evenOrbit i).mem_iff.2 (mem_oddOrbit.2 hp))
    rw [refl_refl i (dvd_weylOrbit _ (mem_evenOrbit.1 hu) i)]
    simpa using mem_evenOrbit.1 hu

/-- For every product `w` of simple reflections the list contains `wρ` with the sign of `w`. -/
theorem word_mem_weylOrbit (w : List (Fin 4)) :
    (w.foldr refl rho, (-1) ^ w.length) ∈ weylOrbit := by
  induction w with
  | nil => exact rho_mem_weylOrbit
  | cons i w ih => simpa [pow_succ] using refl_mem_weylOrbit ih i

/-! ### Every entry is in the orbit -/

set_option maxRecDepth 100000 in
/-- The only dominant vector in the list is `ρ`, with the sign `1`. -/
theorem dominant_weylOrbit :
    ∀ p ∈ weylOrbit, (∀ i, 0 ≤ wdot p.1 (simple i)) → p = (rho, 1) := by decide +kernel

set_option maxRecDepth 100000 in
lemma wdot_rho_weylOrbit : ∀ p ∈ weylOrbit, wdot p.1 rho ≤ 156 := by decide +kernel

/-- A reflection in a simple root with `(v, αᵢ) < 0` increases `(v, ρ)`. -/
lemma wdot_refl_rho (i : Fin 4) {v : Wt} (h : wdot v (simple i) < 0) :
    wdot v rho < wdot (refl i v) rho := by
  obtain ⟨a, b, c, d⟩ := v
  fin_cases i <;> simp [refl, wdot, simple, rho] at h ⊢ <;> omega

/-- Every entry of the list is `wρ` with the sign of `w`, for a product `w` of simple
reflections. -/
theorem exists_word {p : Wt × ℤ} (hp : p ∈ weylOrbit) :
    ∃ w : List (Fin 4), p.1 = w.foldr refl rho ∧ p.2 = (-1) ^ w.length := by
  generalize hn : (156 - wdot p.1 rho).toNat = n
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hd : ∀ i, 0 ≤ wdot p.1 (simple i)
    · rw [dominant_weylOrbit p hp hd]
      exact ⟨[], rfl, rfl⟩
    · simp only [not_forall, not_le] at hd
      obtain ⟨i, hi⟩ := hd
      have hq := refl_mem_weylOrbit hp i
      have h1 := wdot_refl_rho i hi
      have h2 : wdot (refl i p.1) rho ≤ 156 := wdot_rho_weylOrbit _ hq
      obtain ⟨w, hw1, hw2⟩ :=
        ih _ (show (156 - wdot (refl i p.1) rho).toNat < n by omega) hq rfl
      refine ⟨i :: w, ?_, ?_⟩
      · rw [List.foldr_cons, ← hw1, refl_refl i (dvd_weylOrbit p hp i)]
      · rw [List.length_cons, pow_succ, ← hw2]; simp

end TripleCoincidence
