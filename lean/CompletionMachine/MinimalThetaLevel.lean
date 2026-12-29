/-
Exact modular level for the odd unary theta series in Section 11.
At a lower unipotent with entry 4qk, the finite Fourier coefficients
are multiplied by e(-kr²/q). Oddness makes all phases on the support
detectable. Two applications give the full square of the effective modulus.
-/
import CompletionMachine.CharacterModulus
import CompletionMachine.ThetaUniqueness

namespace CompletionMachine
open Complex Matrix ModularGroup CongruenceSubgroup MatrixGroups ZMod
noncomputable section

/-- The factor on Γ₁ in (15), equal to the cube of the theta ratio there
when the level is a multiple of four. -/
def thetaWeight (g : SL(2, ℤ)) (z : UpperHalfPlane) : ℂ :=
  jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z) * cocyc g z

lemma thetaWeight_ne_zero (g : SL(2, ℤ)) (z : UpperHalfPlane) : thetaWeight g z ≠ 0 :=
  mul_ne_zero (div_ne_zero (theta_two_ne_zero _) (theta_two_ne_zero _))
    (cocyc_ne_zero g z.im_pos)

variable {q : ℕ} [NeZero q]

/-- Test a single lower unipotent. Only frequencies in the Fourier
support are constrained, which matters for imprimitive characters. -/
theorem theta_phase_obstruction (A : ZMod q → ℂ) (ho : Function.Odd A)
    (k : ℕ) (g : SL(2, ℤ)) (hc : g.1 1 0 = 4 * (q : ℤ) * k) (hd : g.1 1 1 = 1)
    (ht : ∀ z : UpperHalfPlane, unaryTheta (fun n => A n) (g • z : UpperHalfPlane) =
      thetaWeight g z * unaryTheta (fun n => A n) z) :
    ∀ r : ZMod q, dft A r ≠ 0 → q ∣ k * r.val ^ 2 := by
  let phase (r : ZMod q) := stdAddChar (-(k * r ^ 2 : ZMod q))
  let B := dft.symm (fun r => dft A r * (phase r - 1))
  have hB : dft B = fun r => dft A r * (phase r - 1) := dft.apply_symm_apply _
  have hodd : Function.Odd B := by
    rw [← dft_odd_iff, hB]
    intro r
    simp only [phase, neg_sq, dft_odd_iff.mpr ho r, neg_mul]
  have hg : g ∈ Gamma0 4 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨q * (k : ℤ), by rw [hc]; push_cast; ring⟩
  have hz : B = 0 := by
    apply (unaryTheta_zero_iff B hodd).mp
    intro z
    have hterm (r : ZMod q) :
        thetaPoint q r.val (g • z : UpperHalfPlane) =
          thetaWeight g z * thetaPoint q r.val z * phase r := by
      rw [thetaPoint_smul_phase hg k _ hc z, hd]
      simp [thetaWeight, phase]
    have he :
        thetaWeight g z * (2 * Real.pi * I * unaryTheta (fun n => B n) z) =
          2 * Real.pi * I * unaryTheta (fun n => A n) (g • z : UpperHalfPlane) -
          thetaWeight g z * (2 * Real.pi * I * unaryTheta (fun n => A n) z) := by
      rw [unaryTheta_dft B z.im_pos, unaryTheta_dft A (g • z).im_pos,
        unaryTheta_dft A z.im_pos, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hterm]
      ring
    apply mul_left_cancel₀ (thetaWeight_ne_zero g z)
    apply_fun (fun x => (2 * Real.pi * I : ℂ) * x) using
      (mul_right_injective₀ two_pi_I_ne_zero)
    rw [ht] at he
    linear_combination he
  intro r hr
  have he := congrFun hB r
  rw [hz, map_zero, Pi.zero_apply] at he
  have h1 : phase r = 1 := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hr)
  have hr0 : -(k * r ^ 2 : ZMod q) = 0 :=
    injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  exact neg_eq_zero.mp hr0

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

/-- The candidate level 4 lcm(cond χ, rad f)². -/
def thetaLevel : ℕ := 4 * effectiveModulus χ ^ 2

/-- The weight 3/2 transformation of the paper, equation (15), allowing
*any* Dirichlet character of the proposed level in the multiplier.
As usual for the theta multiplier we take positive levels divisible by 4.
Holomorphy and decay of the fixed series are independent of this test. -/
def HasThetaLevel (N : ℕ) : Prop :=
  0 < N ∧ 4 ∣ N ∧ ∃ ψ : DirichletCharacter ℂ N, ∀ g ∈ Gamma0 N, ∀ z : UpperHalfPlane,
    unaryTheta (fun n => χ n) (g • z : UpperHalfPlane) =
      ψ (g.1 1 1 : ZMod N) * thetaWeight g z * unaryTheta (fun n => χ n) z

private lemma lower_test (ho : χ.Odd) {N : ℕ}
    (ht : ∀ g ∈ Gamma1 N, ∀ z : UpperHalfPlane,
      unaryTheta (fun n => χ n) (g • z : UpperHalfPlane) =
        thetaWeight g z * unaryTheta (fun n => χ n) z)
    (k : ℕ) (hd : N ∣ 4 * effectiveModulus χ * k) : effectiveModulus χ ∣ k := by
  let g := lowerFour ^ ((effectiveModulus χ : ℤ) * k)
  have hc : g.1 1 0 = 4 * (effectiveModulus χ : ℤ) * k := by
    simp [g, lowerFour_zpow, mul_assoc]
  have h1 : g.1 1 1 = 1 := by simp [g, lowerFour_zpow]
  have hg : g ∈ Gamma1 N := by
    rw [Gamma1_mem, hc, h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨by simp [g, lowerFour_zpow], by simp, ?_⟩
    exact_mod_cast hd
  apply effectiveModulus_dvd_of_support χ k
  apply theta_phase_obstruction _ (reducedChar_odd χ ho).to_fun k g hc h1
  simpa only [reducedChar_int] using ht g hg

/-- The lower bound already follows from the law on Γ₁(N).
For N = 4m first test the lower entry 4qm. This gives q ∣ m.
The test at 4m itself then gives q ∣ m/q. -/
theorem thetaLevel_dvd_of_gammaOne (ho : χ.Odd) {N : ℕ} (h4 : 4 ∣ N)
    (ht : ∀ g ∈ Gamma1 N, ∀ z : UpperHalfPlane,
      unaryTheta (fun n => χ n) (g • z : UpperHalfPlane) =
        thetaWeight g z * unaryTheta (fun n => χ n) z) :
    thetaLevel χ ∣ N := by
  obtain ⟨m, rfl⟩ := h4
  obtain ⟨k, rfl⟩ := lower_test χ ho ht m ⟨effectiveModulus χ, by ring⟩
  obtain ⟨l, rfl⟩ := lower_test χ ho ht k (by rw [mul_assoc])
  exact ⟨l, by unfold thetaLevel; ring⟩

private lemma lowerRight_coprime {N : ℕ} {g : SL(2, ℤ)} (hg : g ∈ Gamma0 N) :
    IsCoprime (g.1 1 1) (N : ℤ) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  have h := g.2
  rw [Matrix.det_fin_two, ht] at h
  exact ⟨g.1 0 0, -t * g.1 0 1, by linear_combination h⟩

/-- At the reduced level the original multiplier χ(d) is unchanged. -/
theorem theta_transform_of_dvd {N : ℕ} (hd : thetaLevel χ ∣ N) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 N) (z : UpperHalfPlane) :
    unaryTheta (fun n => χ n) (g • z : UpperHalfPlane) =
      χ (g.1 1 1 : ZMod f) * thetaWeight g z * unaryTheta (fun n => χ n) z := by
  have hg' : g ∈ Gamma0 (4 * effectiveModulus χ ^ 2) := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (Int.natCast_dvd_natCast.mpr hd).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg))
  simpa only [reducedChar_int, thetaWeight, mul_assoc] using
    unaryTheta_smul (reducedChar χ) hg' z

/-- The complete divisibility criterion, even if the multiplier character
is allowed to vary with the level. -/
theorem hasThetaLevel_iff (ho : χ.Odd) (N : ℕ) :
    HasThetaLevel χ N ↔ 0 < N ∧ thetaLevel χ ∣ N := by
  constructor
  · rintro ⟨hN, h4, ψ, hψ⟩
    refine ⟨hN, thetaLevel_dvd_of_gammaOne χ ho h4 ?_⟩
    intro g hg z
    obtain ⟨-, hd, hc⟩ := (Gamma1_mem N g).mp hg
    rw [hψ g (Gamma0_mem.mpr hc) z, hd, map_one, one_mul]
  · rintro ⟨hN, hd⟩
    have hd' : 4 * effectiveModulus χ ^ 2 ∣ N := hd
    have hq := dvd_trans (dvd_pow_self (effectiveModulus χ) (by decide : 2 ≠ 0))
      ((dvd_mul_left _ 4).trans hd')
    refine ⟨hN, (dvd_mul_right _ _).trans hd',
      DirichletCharacter.changeLevel hq (reducedChar χ), ?_⟩
    intro g hg z
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ hq (lowerRight_coprime hg),
      reducedChar_int]
    exact theta_transform_of_dvd χ hd hg z

/-- Minimal modular level of the unary theta series attached to an odd
Dirichlet character of arbitrary positive modulus. -/
theorem minimal_theta_level (ho : χ.Odd) :
    IsLeast {N : ℕ | HasThetaLevel χ N}
      (4 * (Nat.lcm χ.conductor (∏ p ∈ f.primeFactors, p)) ^ 2) := by
  change IsLeast {N : ℕ | HasThetaLevel χ N} (thetaLevel χ)
  refine ⟨(hasThetaLevel_iff χ ho _).mpr ⟨?_, dvd_refl _⟩, ?_⟩
  · unfold thetaLevel
    exact Nat.mul_pos (by decide) (pow_pos (NeZero.pos _) _)
  · intro N hN
    exact Nat.le_of_dvd hN.1 ((hasThetaLevel_iff χ ho N).mp hN).2

/-- In the usual cubic theta multiplier convention, allow any Nebentypus
of level N. The same exact level works in both conventions. -/
def HasThetaCubeLevel (N : ℕ) : Prop :=
  0 < N ∧ 4 ∣ N ∧ ∃ ψ : DirichletCharacter ℂ N, ∀ g ∈ Gamma0 N, ∀ z : UpperHalfPlane,
    unaryTheta (fun n => χ n) (g • z : UpperHalfPlane) =
      ψ (g.1 1 1 : ZMod N) *
        (jacobiTheta (2 * (g • z : UpperHalfPlane)) / jacobiTheta (2 * z)) ^ 3 *
        unaryTheta (fun n => χ n) z

/-- Exact divisibility in the cubic convention, with Nebentypus χ times χ₄
in the sufficient direction. -/
theorem hasThetaCubeLevel_iff (ho : χ.Odd) (N : ℕ) :
    HasThetaCubeLevel χ N ↔ 0 < N ∧ thetaLevel χ ∣ N := by
  constructor
  · rintro ⟨hN, h4, ψ, hψ⟩
    refine ⟨hN, thetaLevel_dvd_of_gammaOne χ ho h4 ?_⟩
    intro g hg z
    obtain ⟨-, hd, hc⟩ := (Gamma1_mem N g).mp hg
    have hg4 : g ∈ Gamma0 4 := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (Int.natCast_dvd_natCast.mpr h4).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
    have hd4 : (g.1 1 1 : ZMod 4) = 1 := by
      have he := congrArg (ZMod.castHom h4 (ZMod 4)) hd
      rwa [map_intCast, map_one] at he
    rw [hψ g (Gamma0_mem.mpr hc) z, hd, map_one, one_mul, pow_succ _ 2,
      theta_quotient_sq hg4, hd4, map_one, Int.cast_one, one_mul, thetaWeight]
    ring
  · rintro ⟨hN, hd⟩
    have hd' : 4 * effectiveModulus χ ^ 2 ∣ N := hd
    have h4 := (dvd_mul_right _ _).trans hd'
    have hq := dvd_trans (dvd_pow_self (effectiveModulus χ) (by decide : 2 ≠ 0))
      ((dvd_mul_left _ 4).trans hd')
    let ε : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    refine ⟨hN, h4, DirichletCharacter.changeLevel hq (reducedChar χ) *
      DirichletCharacter.changeLevel h4 ε, ?_⟩
    intro g hg z
    have hg' : g ∈ Gamma0 (4 * effectiveModulus χ ^ 2) := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (Int.natCast_dvd_natCast.mpr hd').trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg))
    rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ hq
      (lowerRight_coprime hg), DirichletCharacter.changeLevel_eq_cast_of_dvd' _ h4
      (lowerRight_coprime hg), reducedChar_int]
    have he := unaryTheta_smul_cube (reducedChar χ) hg' z
    simp only [reducedChar_int] at he
    exact he

omit [NeZero f] in
theorem thetaLevel_of_primitive (hχ : χ.IsPrimitive) : thetaLevel χ = 4 * f ^ 2 := by
  unfold thetaLevel effectiveModulus
  rw [show χ.conductor = f from hχ, Nat.lcm_eq_left (Nat.prod_primeFactors_dvd f)]

end
end CompletionMachine
