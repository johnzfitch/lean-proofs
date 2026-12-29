/-
"The Astroid Tower", Proposition 7.2: the number of Lamé species of a given order. For the index
`m = p/q` in lowest terms the order is `pq` if `m > 0` and `2pq` if `m < 0`, and the number of
indices of order `n` depends only on the number of prime factors of `n` and on `n` modulo `4`. In
this file the order is the number `lameOrder m`. That it is the order of the curve is `lame_order`
in `LameOrder.lean`.

The count rests on the fact that a number `N ≥ 1` is a product of two coprime factors, in order, in
`2^ω(N)` ways, one for each set of prime factors.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace AstroidTower

open Finset

/-- The number `pq` or `2pq`, by the sign of `m = p/q` in lowest terms. It is the order of the Lamé
curve of index `m`, by `lame_order` in `LameOrder.lean`. -/
def lameOrder (m : ℚ) : ℕ := if 0 < m then m.num.natAbs * m.den else 2 * (m.num.natAbs * m.den)

/-- The Lamé species of order `n`: the indices `m ≠ 0` with `lameOrder m = n`. By `mem_species_iff`
in `LameOrder.lean` these are the indices whose curve has the order `n`. -/
def species (n : ℕ) : Set ℚ := {m | m ≠ 0 ∧ lameOrder m = n}

/-! ### Products of two coprime factors -/

/-- The ordered pairs of coprime numbers with product `N`. -/
def coprimePairs (N : ℕ) : Finset (ℕ × ℕ) := {x ∈ N.divisorsAntidiagonal | Nat.Coprime x.1 x.2}

lemma mem_coprimePairs {N : ℕ} (hN : N ≠ 0) {x : ℕ × ℕ} :
    x ∈ coprimePairs N ↔ x.1 * x.2 = N ∧ Nat.Coprime x.1 x.2 := by
  simp [coprimePairs, hN]

lemma primeFactors_prod_pow {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {f : ℕ → ℕ}
    (hf : ∀ p ∈ s, f p ≠ 0) : (∏ p ∈ s, p ^ f p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have hf' : ∀ p ∈ s, f p ≠ 0 := fun p hp => hf p (mem_insert_of_mem hp)
    have ha' := hs a (mem_insert_self a s)
    rw [prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ ha'.ne_zero)
      (prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hs' p hp).ne_zero), ih hs' hf',
      Nat.primeFactors_prime_pow (hf a (mem_insert_self a s)) ha', insert_eq]

/-- A number `N ≥ 1` is a product of two coprime factors, in order, in `2^ω(N)` ways. -/
theorem card_coprimePairs {N : ℕ} (hN : N ≠ 0) :
    (coprimePairs N).card = 2 ^ N.primeFactors.card := by
  rw [← card_powerset]
  refine card_nbij' (fun x => x.1.primeFactors)
    (fun s => (∏ p ∈ s, p ^ N.factorization p, ∏ p ∈ N.primeFactors \ s, p ^ N.factorization p))
    ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1, -⟩ := (mem_coprimePairs hN).1 (mem_coe.1 hx)
    exact mem_coe.2 (mem_powerset.2 (Nat.primeFactors_mono ⟨x.2, h1.symm⟩ hN))
  · intro s hs
    have hs : s ⊆ N.primeFactors := mem_powerset.1 (mem_coe.1 hs)
    refine mem_coe.2 ((mem_coprimePairs hN).2 ⟨?_, ?_⟩)
    · simp only
      rw [mul_comm, prod_sdiff hs]
      exact Nat.prod_factorization_pow_eq_self hN
    · refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hs hp))
        (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hq).1)).2 ?_)
      rintro rfl; exact (mem_sdiff.1 hq).2 hp
  · intro x hx
    obtain ⟨h1, h2⟩ := (mem_coprimePairs hN).1 (mem_coe.1 hx)
    have h01 : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at h1; exact hN h1.symm
    have h02 : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at h1; exact hN h1.symm
    have key : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → a * b = N → Nat.Coprime a b →
        ∏ p ∈ a.primeFactors, p ^ N.factorization p = a := by
      intro a b ha hb hab hc
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self ha]
      refine prod_congr rfl fun p hp => ?_
      suffices h : b.factorization p = 0 by
        rw [← hab, Nat.factorization_mul ha hb, Finsupp.add_apply, h, add_zero]
      refine Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact hp'.one_lt.ne' (Nat.dvd_one.1 (hc ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd))
    have e : N.primeFactors \ x.1.primeFactors = x.2.primeFactors := by
      rw [← h1, Nat.primeFactors_mul h01 h02, union_sdiff_left,
        sdiff_eq_self_of_disjoint (h2.disjoint_primeFactors.symm)]
    refine Prod.ext ?_ ?_
    · exact key h01 h02 h1 h2
    · simp only
      rw [e]; exact key h02 h01 (by rw [mul_comm, h1]) h2.symm
  · intro s hs
    have hs : s ⊆ N.primeFactors := mem_powerset.1 (mem_coe.1 hs)
    exact primeFactors_prod_pow (fun p hp => Nat.prime_of_mem_primeFactors (hs hp)) fun p hp =>
      (Nat.mem_primeFactors.1 (hs hp)).1.factorization_pos_of_dvd hN
        (Nat.dvd_of_mem_primeFactors (hs hp)) |>.ne'

/-! ### The count -/

lemma ncard_pos_index {n : ℕ} (hn : n ≠ 0) :
    {m : ℚ | 0 < m ∧ m.num.natAbs * m.den = n}.ncard = 2 ^ n.primeFactors.card := by
  rw [← card_coprimePairs hn, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun m _ => (m.num.natAbs, m.den)) ?_ ?_ ?_
  · rintro m ⟨-, h⟩
    exact mem_coe.2 ((mem_coprimePairs hn).2 ⟨h, m.reduced⟩)
  · rintro a b ⟨ha, -⟩ ⟨hb, -⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Rat.ext ?_ h2
    rw [← Int.natAbs_of_nonneg (Rat.num_pos.2 ha).le, ← Int.natAbs_of_nonneg (Rat.num_pos.2 hb).le,
      h1]
  · rintro ⟨a, b⟩ hx
    obtain ⟨h1, h2⟩ := (mem_coprimePairs hn).1 (mem_coe.1 hx)
    simp only at h1 h2
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using h1.symm))
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using h1.symm))
    have ha' : (0 : ℚ) < a := by exact_mod_cast ha
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    have e1 : ((a : ℤ) / (b : ℤ) : ℚ).num = a := Rat.num_div_eq_of_coprime (by exact_mod_cast hb) h2
    have e2 : (((a : ℤ) / (b : ℤ) : ℚ).den : ℤ) = b :=
      Rat.den_div_eq_of_coprime (by exact_mod_cast hb) h2
    have e2' : ((a : ℤ) / (b : ℤ) : ℚ).den = b := by exact_mod_cast e2
    refine ⟨((a : ℤ) / (b : ℤ) : ℚ), ⟨?_, ?_⟩, ?_⟩
    · rw [Int.cast_natCast, Int.cast_natCast]; exact div_pos ha' hb'
    · rw [e1, e2', Int.natAbs_natCast, h1]
    · rw [e1, e2', Int.natAbs_natCast]

lemma species_eq (n : ℕ) : species n = {m : ℚ | 0 < m ∧ m.num.natAbs * m.den = n} ∪
    (fun m => -m) '' {m : ℚ | 0 < m ∧ 2 * (m.num.natAbs * m.den) = n} := by
  ext m
  constructor
  · rintro ⟨h0, h⟩
    rcases lt_or_gt_of_ne h0 with hm | hm
    · right
      rw [lameOrder, ite_eq_right (not_lt.2 hm.le)] at h
      exact ⟨-m, ⟨by linarith, by rw [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.natAbs_neg,
        h]⟩, neg_neg m⟩
    · left
      rw [lameOrder, ite_eq_left hm] at h
      exact ⟨hm, h⟩
  · rintro (⟨hm, h⟩ | ⟨m, ⟨hm, h⟩, rfl⟩)
    · exact ⟨hm.ne', by rw [lameOrder, ite_eq_left hm, h]⟩
    · refine ⟨neg_ne_zero.2 hm.ne', ?_⟩
      rw [lameOrder, ite_eq_right (by linarith), Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den,
        Int.natAbs_neg, h]

lemma finite_pos_index {n : ℕ} (hn : n ≠ 0) :
    {m : ℚ | 0 < m ∧ m.num.natAbs * m.den = n}.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [ncard_pos_index hn]; positivity)

lemma ncard_species {n : ℕ} (hn : n ≠ 0) : (species n).ncard =
    2 ^ n.primeFactors.card + if 2 ∣ n then 2 ^ (n / 2).primeFactors.card else 0 := by
  have hinj : Function.Injective fun m : ℚ => -m := neg_injective
  have hd : Disjoint {m : ℚ | 0 < m ∧ m.num.natAbs * m.den = n}
      ((fun m => -m) '' {m : ℚ | 0 < m ∧ 2 * (m.num.natAbs * m.den) = n}) := by
    rw [Set.disjoint_left]
    rintro m ⟨hm, -⟩ ⟨m', ⟨hm', -⟩, rfl⟩
    simp only at hm
    linarith
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2
    have hk : k ≠ 0 := by rintro rfl; exact hn rfl
    have e : {m : ℚ | 0 < m ∧ 2 * (m.num.natAbs * m.den) = 2 * k} =
        {m : ℚ | 0 < m ∧ m.num.natAbs * m.den = k} := by
      ext m
      simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun _ => by omega
    rw [species_eq, Set.ncard_union_eq hd (finite_pos_index hn)
      (by rw [e]; exact (finite_pos_index hk).image _), ncard_pos_index hn, e,
      Set.ncard_image_of_injective _ hinj, ncard_pos_index hk, ite_eq_left (dvd_mul_right 2 k),
      Nat.mul_div_cancel_left k two_pos]
  · have e : {m : ℚ | 0 < m ∧ 2 * (m.num.natAbs * m.den) = n} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ h => h2 ⟨_, h.symm⟩
    rw [species_eq, e, Set.image_empty, Set.union_empty, ncard_pos_index hn, ite_eq_right h2,
      add_zero]

/-- **Proposition 7.2**, the species count: with `k` the number of distinct prime factors of
`n ≥ 1`, there are `2^k` species of order `n` for odd `n`, `3 · 2^(k-1)` for `n ≡ 2 (mod 4)` and
`2^(k+1)` for `4 ∣ n`. -/
theorem species_card {n : ℕ} (hn : n ≠ 0) :
    (n % 2 = 1 → (species n).ncard = 2 ^ n.primeFactors.card) ∧
    (n % 4 = 2 → (species n).ncard = 3 * 2 ^ (n.primeFactors.card - 1)) ∧
    (n % 4 = 0 → (species n).ncard = 2 ^ (n.primeFactors.card + 1)) := by
  rw [ncard_species hn]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_right (by omega), add_zero]
  · obtain ⟨k, rfl⟩ : 2 ∣ n := by omega
    have hk : k ≠ 0 := by rintro rfl; exact hn rfl
    have hc : Nat.Coprime 2 k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    have e : (2 * k).primeFactors.card = k.primeFactors.card + 1 := by
      rw [hc.primeFactors_mul, card_union_of_disjoint hc.disjoint_primeFactors,
        Nat.prime_two.primeFactors, card_singleton, add_comm]
    rw [ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos, e, Nat.add_sub_cancel,
      pow_succ]
    ring
  · obtain ⟨k, rfl⟩ : 2 ∣ n := by omega
    have hk : k ≠ 0 := by rintro rfl; exact hn rfl
    have e : (2 * k).primeFactors = k.primeFactors := by
      rw [Nat.primeFactors_mul two_ne_zero hk, Nat.prime_two.primeFactors, union_eq_right,
        singleton_subset_iff, Nat.mem_primeFactors]
      exact ⟨Nat.prime_two, by omega, hk⟩
    rw [ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos, e, pow_succ]
    ring

/-- The astroid has index `2/3` and order `6`. -/
theorem lameOrder_astroid : lameOrder (2 / 3) = 6 := by
  have h1 : (2 / 3 : ℚ).num = 2 := by decide +kernel
  have h2 : (2 / 3 : ℚ).den = 3 := by decide +kernel
  rw [lameOrder, ite_eq_left (by norm_num), h1, h2]
  rfl

end AstroidTower
