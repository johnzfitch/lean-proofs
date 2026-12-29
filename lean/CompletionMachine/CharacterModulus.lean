/-
The additive period of a Dirichlet character, including its zeros.
The conductor controls the units and the prime divisors control the zeros.
-/
import CompletionMachine.ThetaFactor
import Mathlib.Data.Nat.Squarefree

namespace CompletionMachine
open DirichletCharacter
noncomputable section
variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

/-- The lcm of the conductor and the squarefree kernel of the modulus. -/
def effectiveModulus := Nat.lcm χ.conductor (∏ p ∈ f.primeFactors, p)

omit [NeZero f] in
lemma effectiveModulus_dvd : effectiveModulus χ ∣ f :=
  Nat.lcm_dvd χ.conductor_dvd_level (Nat.prod_primeFactors_dvd f)

instance : NeZero (effectiveModulus χ) :=
  ⟨ne_zero_of_dvd_ne_zero (NeZero.ne f) (effectiveModulus_dvd χ)⟩

lemma factors_effective : χ.FactorsThrough (effectiveModulus χ) :=
  χ.factorsThrough_conductor.mono χ (Nat.dvd_lcm_left ..) (effectiveModulus_dvd χ)

/-- The same coefficient sequence at its effective modulus. -/
def reducedChar : DirichletCharacter ℂ (effectiveModulus χ) := (factors_effective χ).χ₀

lemma coprime_effective (n : ℕ) :
    n.Coprime (effectiveModulus χ) ↔ n.Coprime f := by
  refine ⟨fun h => Nat.coprime_of_dvd fun p hp hn hf => ?_,
    Nat.Coprime.of_dvd_right (effectiveModulus_dvd χ)⟩
  have hd : p ∣ effectiveModulus χ :=
    (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hf, NeZero.ne f⟩)).trans
      (Nat.dvd_lcm_right ..)
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hn h)) hd

lemma reducedChar_nat (n : ℕ) : reducedChar χ n = χ n := by
  have ha (d : ℕ) (ψ : DirichletCharacter ℂ d) :
      ψ (n : ZMod d) = 0 ↔ ¬ n.Coprime d := by
    simpa [Nat.isCoprime_iff_coprime] using ψ.apply_eq_zero_iff (n : ℤ)
  by_cases hn : n.Coprime f
  · have he : changeLevel (effectiveModulus_dvd χ) (reducedChar χ) = χ :=
      (factors_effective χ).eq_changeLevel.symm
    have h := changeLevel_eq_cast_of_dvd' (reducedChar χ) (effectiveModulus_dvd χ)
      (Nat.isCoprime_iff_coprime.mpr hn)
    rw [he] at h
    simpa using h.symm
  · rw [(ha _ _).2 (mt (coprime_effective χ n).mp hn), (ha _ _).2 hn]

lemma reducedChar_int (n : ℤ) : reducedChar χ n = χ n := by
  have he := reducedChar_nat χ (n : ZMod f).val
  rw [ZMod.natCast_zmod_val] at he
  rw [← he]
  have hh := congrArg (ZMod.castHom (effectiveModulus_dvd χ) (ZMod (effectiveModulus χ)))
    (ZMod.natCast_zmod_val (n : ZMod f))
  rw [map_natCast, map_intCast] at hh
  rw [hh]

lemma reducedChar_odd (ho : χ.Odd) : (reducedChar χ).Odd := by
  simpa [DirichletCharacter.Odd] using (reducedChar_int χ (-1)).trans (by simpa using
    (show χ (-1) = -1 from ho))

/-- Any divisor of the original level that detects the residue one even
on nonunits must be divisible by the effective modulus. -/
lemma effectiveModulus_min {d : ℕ} (hd : d ∣ f)
    (h : ∀ n : ℕ, (n : ZMod d) = 1 → χ n = 1) : effectiveModulus χ ∣ d := by
  have hd0 := ne_zero_of_dvd_ne_zero (NeZero.ne f) hd
  apply Nat.lcm_dvd
  · apply χ.conductor_dvd_of_mem_conductorSet
    apply (factorsThrough_iff_ker_unitsMap hd).mpr
    intro u hu
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
    have he : ((u.val.val : ℕ) : ZMod d) = 1 := by
      rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, Units.val_one] at hu
      simpa only [← ZMod.cast_natCast hd u.val.val, ZMod.natCast_zmod_val] using hu
    simpa using h _ he
  · rw [Nat.prod_primeFactors_dvd_iff hd0]
    intro p hp
    obtain ⟨hpr, hpf, -⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, hd0⟩
    by_contra hpd
    obtain ⟨a, hap, had⟩ := Nat.chineseRemainder (hpr.coprime_iff_not_dvd.mpr hpd) 0 1
    have hh := h a (by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr had)
    have hz := χ.apply_eq_zero_iff (a : ℤ)
    simp only [Int.cast_natCast, Nat.isCoprime_iff_coprime, hh, one_ne_zero,
      false_iff, not_not] at hz
    exact (hpr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right hpf hz).symm)
      (Nat.modEq_zero_iff_dvd.mp hap)

/-- The full sequence, extended by zero off the units, has exact
additive period lcm(cond χ, rad f). The proposed period need not divide f. -/
theorem character_period_iff (d : ℕ) :
    Function.Periodic (fun n : ℤ => χ n) (d : ℤ) ↔ effectiveModulus χ ∣ d := by
  constructor
  · intro hd
    have hf : Function.Periodic (fun n : ℤ => χ n) (f : ℤ) := by
      intro n
      simp
    have hg : Function.Periodic (fun n : ℤ => χ n) (f.gcd d : ℤ) := by
      rw [Nat.gcd_eq_gcd_ab, mul_comm (f : ℤ), mul_comm (d : ℤ)]
      exact (hf.int_mul _).add_period (hd.int_mul _)
    refine dvd_trans (effectiveModulus_min χ (Nat.gcd_dvd_left f d) ?_) (Nat.gcd_dvd_right f d)
    intro n hn
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) - 1) (f.gcd d)).mp
      (by push_cast; rw [hn, sub_self])
    have he : 1 + k * (f.gcd d : ℤ) = n := by rw [mul_comm, ← hk]; ring
    have h := hg.int_mul k 1
    simp only [Int.cast_id, he] at h
    simpa using h
  · rintro ⟨k, rfl⟩ n
    dsimp only
    rw [← reducedChar_int χ, ← reducedChar_int χ]
    simp

open ZMod

/-- If every frequency is a multiple of p, Fourier inversion gives a
period q/p. It suffices to test the residue one. -/
lemma dft_support_period {q p : ℕ} [NeZero q] (hp : p ∣ q)
    {A : ZMod q → ℂ} (hs : ∀ r, dft A r ≠ 0 → p ∣ r.val)
    {n : ℕ} (hn : (n : ZMod (q / p)) = 1) : A n = A 1 := by
  have he : ∀ r : ZMod q, dft A r ≠ 0 → r * n = r * 1 := by
    intro r hr
    have hnd := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) - 1) (q / p)).mp
      (by push_cast; rw [hn, sub_self])
    have hd : (q : ℤ) ∣ (r.val : ℤ) * ((n : ℤ) - 1) := by
      have hh := mul_dvd_mul (show (p : ℤ) ∣ r.val by exact_mod_cast hs r hr) hnd
      rwa [← Nat.cast_mul, Nat.mul_div_cancel' hp] at hh
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one,
      ZMod.natCast_zmod_val, mul_sub, sub_eq_zero] at hz
    exact hz
  calc
    A n = dft.symm (dft A) n := by rw [dft.symm_apply_apply]
    _ = dft.symm (dft A) 1 := by
      rw [invDFT_apply, invDFT_apply]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : dft A r = 0
      · simp [hr]
      rw [he r hr]
    _ = _ := by rw [dft.symm_apply_apply]

private lemma prime_obstruction {q k : ℕ} [NeZero q] (h : ¬q ∣ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ∀ r : ℕ, q ∣ k * r ^ 2 → p ∣ r := by
  have hq := Nat.gcd_dvd_left q k
  have hk := Nat.gcd_dvd_right q k
  have hg := Nat.gcd_pos_of_pos_left k (NeZero.pos q)
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show q / q.gcd k ≠ 1 from by
    intro he
    have hq' := Nat.mul_div_cancel' hq
    rw [he, mul_one] at hq'
    exact h (hq' ▸ hk))
  refine ⟨p,hp,hp'.trans (Nat.div_dvd_of_dvd hq), fun r hr => ?_⟩
  have hd : q / q.gcd k ∣ k / q.gcd k * r ^ 2 := by
    rw [Nat.div_dvd_iff_dvd_mul hq hg, ← mul_assoc, Nat.mul_div_cancel' hk]
    exact hr
  exact hp.dvd_of_dvd_pow (hp'.trans ((Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left hd))

/-- A quadratic phase fixing all nonzero Fourier coefficients must be
trivial at the effective modulus. No nonvanishing Gauss sum is needed. -/
theorem effectiveModulus_dvd_of_support {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (k : ℕ) (hs : ∀ r, dft (reducedChar χ) r ≠ 0 → effectiveModulus χ ∣ k * r.val ^ 2) :
    effectiveModulus χ ∣ k := by
  by_contra h
  obtain ⟨p, hp, hpq, hh⟩ := prime_obstruction h
  have hmin : effectiveModulus χ ∣ effectiveModulus χ / p := by
    apply effectiveModulus_min χ ((Nat.div_dvd_of_dvd hpq).trans (effectiveModulus_dvd χ))
    intro n hn
    rw [← reducedChar_nat χ, dft_support_period hpq (A := reducedChar χ)
      (fun r hr => hh _ (hs r hr)) hn, map_one]
  exact (Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hpq) hp.pos)
    (Nat.div_lt_self (NeZero.pos _) hp.one_lt)) hmin

end
end CompletionMachine
