/-
"Two Apparatuses", Remark 6.2: Jacobi's formula `r₂(N) = 4 Σ_{d ∣ N} χ₄(d)` for the number `r₂(N)`
of pairs of integers with `x² + y² = N`, and with it `4 A_{1/4}(x) = Σ*_{1 ≤ N ≤ x} r₂(N)`.

The paper cites Jacobi's formula. The proof here is an induction on `N` in the ring `ℤ[i]` of
Gaussian integers, where `r₂(N)` is the number of elements of norm `N`. For a prime `p` both sides
satisfy the relation `c(pN) = c(N) + χ₄(p) (c(N) - c(N/p))`, with `c(N/p) = 0` if `p ∤ N`. For the
number of elements of norm `pN` it says how many are divisible by a prime factor of `p` in `ℤ[i]`.
-/
import Mathlib.NumberTheory.SumTwoSquares
import TwoApparatuses.Lambert

namespace TwoApparatuses

open Finset ZMod

local notation "ℤ[i]" => GaussianInt

/-- The number `r₂(N)` of pairs of integers `(x, y)` with `x² + y² = N`. -/
noncomputable def r₂ (N : ℕ) : ℕ := {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = N}.ncard

/-- The Gaussian integers of norm `N`. -/
def gaussNorm (N : ℕ) : Set ℤ[i] := {z | z.norm = N}

lemma norm_eq (z : ℤ[i]) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma r₂_eq (N : ℕ) : r₂ N = (gaussNorm N).ncard := by
  have h : {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = N} = (fun z : ℤ[i] => (z.re, z.im)) '' gaussNorm N := by
    ext ⟨x, y⟩
    constructor
    · intro h
      exact ⟨⟨x, y⟩, by rw [gaussNorm, Set.mem_ofPred_eq, norm_eq]; exact h, rfl⟩
    · rintro ⟨z, hz, h⟩
      rw [gaussNorm, Set.mem_ofPred_eq, norm_eq] at hz
      rw [← h]; exact hz
  rw [r₂, h, Set.ncard_image_of_injective]
  intro z w h
  simp only [Prod.mk.injEq] at h
  exact Zsqrtd.ext h.1 h.2

lemma finite_gaussNorm (N : ℕ) : (gaussNorm N).Finite := by
  have h1 : ((Set.Icc (-(N : ℤ)) N) ×ˢ (Set.Icc (-(N : ℤ)) N)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine (h1.preimage (f := fun z : ℤ[i] => (z.re, z.im)) ?_).subset fun z hz => ?_
  · intro z _ w _ h
    simp only [Prod.mk.injEq] at h
    exact Zsqrtd.ext h.1 h.2
  · rw [gaussNorm, Set.mem_ofPred_eq, norm_eq] at hz
    have h2 : |z.re| ≤ N := by
      rw [← Int.natCast_natAbs]
      have := Int.natAbs_le_self_sq z.re
      nlinarith [sq_nonneg z.im]
    have h3 : |z.im| ≤ N := by
      rw [← Int.natCast_natAbs]
      have := Int.natAbs_le_self_sq z.im
      nlinarith [sq_nonneg z.re]
    exact ⟨abs_le.1 h2, abs_le.1 h3⟩

/-- Multiplication by an element of norm `p` maps the elements of norm `N` onto the elements of norm
`pN` that it divides. -/
lemma ncard_dvd {p : ℕ} (hp : p ≠ 0) (N : ℕ) {w : ℤ[i]} (hw : w.norm = p) :
    {z ∈ gaussNorm (p * N) | w ∣ z}.ncard = (gaussNorm N).ncard := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Zsqrtd.norm_zero] at hw
    exact hp (by exact_mod_cast hw.symm)
  have h : {z ∈ gaussNorm (p * N) | w ∣ z} = (fun z => w * z) '' gaussNorm N := by
    ext z
    constructor
    · rintro ⟨hz, v, rfl⟩
      refine ⟨v, ?_, rfl⟩
      rw [gaussNorm, Set.mem_ofPred_eq, Zsqrtd.norm_mul, hw, Nat.cast_mul] at hz
      exact mul_left_cancel₀ (by exact_mod_cast hp) hz
    · rintro ⟨v, hv, rfl⟩
      rw [gaussNorm, Set.mem_ofPred_eq] at hv
      exact ⟨by rw [gaussNorm, Set.mem_ofPred_eq, Zsqrtd.norm_mul, hw, hv, Nat.cast_mul],
        dvd_mul_right _ _⟩
  rw [h, Set.ncard_image_of_injective _ (mul_right_injective₀ hw0)]

/-- The elements of norm `pN` that are divisible by `p` correspond to the elements of norm `N/p`. -/
lemma ncard_dvd_prime {p : ℕ} (hp : p ≠ 0) (N : ℕ) :
    {z ∈ gaussNorm (p * N) | (p : ℤ[i]) ∣ z}.ncard =
      if p ∣ N then (gaussNorm (N / p)).ncard else 0 := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  split_ifs with h
  · obtain ⟨M, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), ← mul_assoc]
    exact ncard_dvd (mul_ne_zero hp hp) M (by rw [Zsqrtd.norm_natCast, Nat.cast_mul])
  · rw [Set.ncard_eq_zero ((finite_gaussNorm _).subset fun z hz => hz.1)]
    refine Set.eq_empty_of_forall_notMem fun z hz => h ?_
    obtain ⟨hz, v, rfl⟩ := hz
    rw [gaussNorm, Set.mem_ofPred_eq, Zsqrtd.norm_mul, Zsqrtd.norm_natCast, Nat.cast_mul,
      mul_assoc] at hz
    have h1 := mul_left_cancel₀ hp' hz
    exact Int.natCast_dvd_natCast.1 ⟨_, h1.symm⟩

/-! ### The relation for a prime -/

lemma prime_of_norm {p : ℕ} (hp : p.Prime) {w : ℤ[i]} (hw : w.norm = p) : Prime w := by
  refine Irreducible.prime ⟨fun h => ?_, fun a b hab => ?_⟩
  · have := Zsqrtd.norm_eq_one_iff.2 h
    rw [hw, Int.natAbs_natCast] at this
    exact hp.one_lt.ne' this
  · have h1 : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab, hw, Int.natAbs_natCast]
    rcases Nat.prime_mul_iff.1 (h1 ▸ hp) with h | h
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.1 h.2)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.1 h.2)

/-- An element of norm `p` divides `z` or `z̄` if `p` divides the norm of `z`. -/
lemma dvd_or_dvd_star {p : ℕ} (hp : p.Prime) {w z : ℤ[i]} (hw : w.norm = p) {N : ℕ}
    (hz : z ∈ gaussNorm (p * N)) : w ∣ z ∨ star w ∣ z := by
  have h1 : w ∣ z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj, hz, Nat.cast_mul, ← hw]
    push_cast
    rw [Zsqrtd.norm_eq_mul_conj, mul_assoc]
    exact dvd_mul_right _ _
  refine ((prime_of_norm hp hw).dvd_or_dvd h1).imp_right fun h => ?_
  obtain ⟨v, hv⟩ := h
  exact ⟨star v, by rw [← star_star z, hv, star_mul, mul_comm]⟩

/-- For a prime `p`, `r₂(pN) = r₂(N) + χ₄(p) (r₂(N) - r₂(N/p))`. -/
lemma gaussNorm_prime_mul {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ((gaussNorm (p * N)).ncard : ℤ) = (gaussNorm N).ncard + χ₄ p *
      ((gaussNorm N).ncard - (if p ∣ N then (gaussNorm (N / p)).ncard else 0 : ℕ)) := by
  have := Fact.mk hp
  have hfin := finite_gaussNorm (p * N)
  rcases hp.eq_two_or_odd with rfl | hodd
  · -- `p = 2`: every element of even norm is divisible by `1 + i`
    have hw : (⟨1, 1⟩ : ℤ[i]).norm = (2 : ℕ) := by rw [norm_eq]; norm_num
    have h1 := ncard_dvd two_ne_zero N hw
    have h2 : {z ∈ gaussNorm (2 * N) | (⟨1, 1⟩ : ℤ[i]) ∣ z} = gaussNorm (2 * N) := by
      refine Set.sep_eq_self_iff_mem_true.2 fun z hz => ?_
      refine (dvd_or_dvd_star hp hw hz).elim id fun h => dvd_trans ⟨⟨0, -1⟩, ?_⟩ h
      ext <;> simp
    rw [h2] at h1
    rw [h1, show χ₄ ((2 : ℕ) : ZMod 4) = 0 from rfl]
    ring
  · have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · -- `p = w w̄`: inclusion and exclusion
      obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
      set w : ℤ[i] := ⟨a, b⟩ with hwdef
      have hw : w.norm = p := by rw [norm_eq, ← hab, hwdef]; push_cast; ring
      have hw' : (star w).norm = p := by rw [Zsqrtd.norm_conj, hw]
      have hww : w * star w = p := by rw [← Zsqrtd.norm_eq_mul_conj, hw]; simp
      have hndvd : ¬ star w ∣ w := by
        intro h
        have h1 : star w ∣ ((2 * a : ℕ) : ℤ[i]) := by
          have h2 : ((2 * a : ℕ) : ℤ[i]) = w + star w := by
            ext <;> simp [hwdef]
            ring
          rw [h2]
          exact dvd_add h dvd_rfl
        obtain ⟨v, hv⟩ := h1
        have h2 := congrArg Zsqrtd.norm hv
        rw [Zsqrtd.norm_mul, hw', Zsqrtd.norm_natCast] at h2
        have h3 : (p : ℤ) ∣ ((2 * a * (2 * a) : ℕ) : ℤ) := ⟨_, by rw [Nat.cast_mul, h2]⟩
        have h4 : p ∣ 2 * a * (2 * a) := by exact_mod_cast h3
        have h5 : p ∣ 2 * a := (hp.dvd_mul.1 h4).elim id id
        rcases hp.dvd_mul.1 h5 with h6 | h6
        · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h6
          omega
        · rcases Nat.eq_zero_or_pos a with h7 | h7
          · rw [h7] at hab
            have h8 : b * b = p := by rw [← hab]; ring
            rcases Nat.prime_mul_iff.1 (h8 ▸ hp) with h9 | h9 <;>
              exact Nat.not_prime_one (h9.2 ▸ h9.1)
          · have := Nat.le_of_dvd h7 h6
            nlinarith [hp.two_le]
      have h1 := ncard_dvd hp.ne_zero N hw
      have h2 := ncard_dvd hp.ne_zero N hw'
      have h3 := ncard_dvd_prime hp.ne_zero N
      set A := {z ∈ gaussNorm (p * N) | w ∣ z} with hA
      set B := {z ∈ gaussNorm (p * N) | star w ∣ z} with hB
      have h5 : A ∪ B = gaussNorm (p * N) := by
        ext z
        refine ⟨fun h => h.elim (fun h => h.1) fun h => h.1, fun hz => ?_⟩
        exact (dvd_or_dvd_star hp hw hz).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
      have h6 : A ∩ B = {z ∈ gaussNorm (p * N) | (p : ℤ[i]) ∣ z} := by
        ext z
        constructor
        · rintro ⟨⟨hz, v, rfl⟩, -, h⟩
          refine ⟨hz, ?_⟩
          obtain ⟨u, rfl⟩ := ((prime_of_norm hp hw').dvd_or_dvd h).resolve_left hndvd
          exact ⟨u, by rw [← hww, mul_assoc]⟩
        · rintro ⟨hz, h⟩
          rw [← hww] at h
          exact ⟨⟨hz, (dvd_mul_right _ _).trans h⟩, hz, (dvd_mul_left _ _).trans h⟩
      have h7 := Set.ncard_union_add_ncard_inter A B (hfin.subset fun z hz => hz.1)
        (hfin.subset fun z hz => hz.1)
      rw [h5, h6, h1, h2, h3] at h7
      rw [χ₄_nat_one_mod_four h4]
      zify at h7 ⊢
      linear_combination h7
    · -- `p` is a prime of `ℤ[i]`: an element whose norm is divisible by `p` is divisible by `p`
      have hpr := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h4
      have h2 : {z ∈ gaussNorm (p * N) | (p : ℤ[i]) ∣ z} = gaussNorm (p * N) := by
        refine Set.sep_eq_self_iff_mem_true.2 fun z hz => ?_
        have h1 : (p : ℤ[i]) ∣ z * star z := by
          rw [← Zsqrtd.norm_eq_mul_conj, hz, Nat.cast_mul]
          push_cast
          exact dvd_mul_right _ _
        refine (hpr.dvd_or_dvd h1).elim id fun h => ?_
        obtain ⟨v, hv⟩ := h
        exact ⟨star v, by rw [← star_star z, hv, star_mul, star_natCast, mul_comm]⟩
      have h3 := ncard_dvd_prime hp.ne_zero N
      rw [h2] at h3
      rw [h3, χ₄_nat_three_mod_four h4]
      ring

/-- For a prime `p`, the divisor sum `c(N) = Σ_{d ∣ N} χ₄(d)` satisfies
`c(pN) = c(N) + χ₄(p) (c(N) - c(N/p))`. -/
lemma divisorSum_prime_mul {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : N ≠ 0) :
    ∑ d ∈ (p * N).divisors, χ₄ d = ∑ d ∈ N.divisors, χ₄ d + χ₄ p * (∑ d ∈ N.divisors, χ₄ d -
      if p ∣ N then ∑ d ∈ (N / p).divisors, χ₄ d else 0) := by
  have hp0 := hp.ne_zero
  have hpN : p * N ≠ 0 := mul_ne_zero hp0 hN
  -- the divisors `d` of `pN` that do not divide `N` are the `p e` with `e ∣ N`, `p e ∤ N`
  have h1 : (p * N).divisors.filter (fun d => ¬ d ∣ N) =
      (N.divisors.filter fun e => ¬ p * e ∣ N).image fun e => p * e := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      have h3 : p ∣ d := by
        by_contra h
        exact h2 (((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm.dvd_of_dvd_mul_left h1)
      obtain ⟨e, rfl⟩ := h3
      exact ⟨e, ⟨⟨(Nat.mul_dvd_mul_iff_left hp.pos).1 h1, hN⟩, h2⟩, rfl⟩
    · rintro ⟨e, ⟨⟨h1, -⟩, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left p h1, hpN⟩, h2⟩
  have h2 : (p * N).divisors.filter (fun d => d ∣ N) = N.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hN⟩, fun h => ⟨⟨h.1.mul_left p, hpN⟩, h.1⟩⟩
  have h3 : ∑ e ∈ N.divisors.filter (fun e => p * e ∣ N), χ₄ e =
      if p ∣ N then ∑ d ∈ (N / p).divisors, χ₄ d else 0 := by
    split_ifs with h
    · obtain ⟨M, rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ hp.pos]
      refine sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [mem_filter, Nat.mem_divisors, Nat.mul_dvd_mul_iff_left hp.pos]
      exact ⟨fun h => ⟨h.2, right_ne_zero_of_mul hN⟩, fun h => ⟨⟨h.1.mul_left p, hN⟩, h.1⟩⟩
    · refine sum_eq_zero fun e he => absurd ((dvd_mul_right p e).trans (mem_filter.1 he).2) h
  have h4 := sum_filter_add_sum_filter_not N.divisors (fun e => p * e ∣ N) fun e => χ₄ e
  rw [← sum_filter_add_sum_filter_not (p * N).divisors (fun d => d ∣ N), h1, h2,
    sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h, ← h4, h3]
  simp only [Nat.cast_mul, map_mul, ← mul_sum]
  ring

/-! ### Jacobi's formula -/

/-- **Jacobi's two-square formula**, cited in **Remark 6.2**: for `N ≥ 1` the number of pairs of
integers with `x² + y² = N` is `r₂(N) = 4 Σ_{d ∣ N} χ₄(d)`. -/
theorem r₂_eq_divisorSum {N : ℕ} (hN : N ≠ 0) : (r₂ N : ℤ) = 4 * ∑ d ∈ N.divisors, χ₄ d := by
  rw [r₂_eq]
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases eq_or_ne N 1 with rfl | h1
    · have h2 : gaussNorm 1 = (({1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Finset ℤ[i]) : Set ℤ[i]) := by
        ext z
        obtain ⟨x, y⟩ := z
        rw [gaussNorm, Set.mem_ofPred_eq, norm_eq]
        simp only [Nat.cast_one, coe_insert, coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Zsqrtd.ext_iff, Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_neg,
          Zsqrtd.im_neg]
        constructor
        · intro h
          have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
          have hx2 : -1 ≤ x := by nlinarith [sq_nonneg y]
          have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
          have hy2 : -1 ≤ y := by nlinarith [sq_nonneg x]
          interval_cases x <;> interval_cases y <;> simp_all
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
      rw [h2, Set.ncard_coe_finset, Nat.divisors_one, sum_singleton, Nat.cast_one, map_one]
      decide
    · set p := N.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime h1
      obtain ⟨M, hM⟩ : p ∣ N := Nat.minFac_dvd N
      have hM0 : M ≠ 0 := by rintro rfl; exact hN (by rw [hM, mul_zero])
      have hMN : M < N := by
        rw [hM]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hM0) hp.one_lt
      rw [hM, gaussNorm_prime_mul hp, divisorSum_prime_mul hp hM0, ih M hMN hM0]
      split_ifs with h
      · have h2 : M / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h) hp.pos).ne'
        rw [ih (M / p) ((Nat.div_le_self _ _).trans_lt hMN) h2]
        ring
      · push_cast; ring

/-- **Remark 6.2** (Specialization to the circle problem). `4 A_{1/4}(x) = Σ*_{1 ≤ N ≤ x} r₂(N)`,
where the term `N = x` has the weight `1/2`. -/
theorem lambertSum_circle {x : ℝ} (hx : 0 < x) :
    4 * lambertSum (1 / 4) x =
      ∑ N ∈ Icc 1 ⌊x⌋₊, (if (N : ℝ) = x then 1 / 2 else 1) * (r₂ N : ℝ) := by
  rw [lambertSum_quarter hx]
  refine sum_congr rfl fun N hN => ?_
  rw [← r₂_eq_divisorSum (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hN).1), Int.cast_natCast]

end TwoApparatuses
