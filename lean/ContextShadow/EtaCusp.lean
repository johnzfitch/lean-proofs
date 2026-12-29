/-
"Every Context Casts a Shadow", Proposition D.1: the functions `η(24tτ)` are cusp forms of weight
`1/2`.

Dedekind's `η` changes under `τ ↦ τ+1` and `τ ↦ -1/τ` by a factor of modulus one and the power
`(cτ+d)^{1/2}`, and these two maps generate `SL(2,ℤ)`. For `γ ∈ Γ₀(N)` one has `Nγτ = γ'(Nτ)` with
`γ' = (a, Nb; c/N, d)`, so `η(Nτ)` has a transformation law of weight `1/2` on `Γ₀(N)`, with a
multiplier of modulus one. At the cusp `A(i∞)` the matrix `(N, 0; 0, 1) A` is the product of a
matrix `B ∈ SL(2,ℤ)` and an upper triangular matrix, so `η(Nτ)` tends to zero there, because `η`
does at `i∞`.
-/
import ContextShadow.Modular
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.Discriminant

namespace ContextShadow

open Complex hiding eta
open Set Filter Topology MatrixGroups ModularForm
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### The transformation law of `η` -/

/-- `η(γτ) = u (cτ+d)^{1/2} η(τ)` with a number `u` of modulus one that depends on `γ` only. -/
def EtaLaw (γ : SL(2, ℤ)) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ τ : ℂ, 0 < τ.im → eta (act γ τ) = u * den γ τ ^ ((1 / 2 : ℝ) : ℂ) * eta τ

private lemma ne_zero_of_norm_one {u : ℂ} (h : ‖u‖ = 1) : u ≠ 0 := fun h0 => by
  rw [h0, norm_zero] at h; exact zero_ne_one h

lemma EtaLaw.mul {A B : SL(2, ℤ)} (hA : EtaLaw A) (hB : EtaLaw B) : EtaLaw (A * B) := by
  obtain ⟨u, hu, h1⟩ := hA
  obtain ⟨v, hv, h2⟩ := hB
  obtain ⟨c, hc, h3⟩ := den_mul_cpow A B (1 / 2)
  have hc0 := ne_zero_of_norm_one hc
  refine ⟨u * v * c⁻¹, by rw [norm_mul, norm_mul, norm_inv, hu, hv, hc]; simp, fun τ hτ => ?_⟩
  rw [act_mul A B hτ, h1 _ (act_im_pos B hτ), h2 τ hτ, h3 τ hτ]
  field_simp

lemma EtaLaw.inv {A : SL(2, ℤ)} (hA : EtaLaw A) : EtaLaw A⁻¹ := by
  obtain ⟨u, hu, h1⟩ := hA
  obtain ⟨c, hc, h3⟩ := den_mul_cpow A A⁻¹ (1 / 2)
  have hu0 := ne_zero_of_norm_one hu
  have hc0 := ne_zero_of_norm_one hc
  refine ⟨u⁻¹ * c, by rw [norm_mul, norm_inv, hu, hc]; simp, fun τ hτ => ?_⟩
  have h4 := h1 _ (act_im_pos A⁻¹ hτ)
  have h5 := h3 τ hτ
  have h6 : act 1 τ = τ := by simp [act, den]
  have h7 : den 1 τ = 1 := by simp [den]
  rw [← act_mul A A⁻¹ hτ, mul_inv_cancel, h6] at h4
  rw [mul_inv_cancel, h7, one_cpow] at h5
  calc eta (act A⁻¹ τ) = u⁻¹ * u * (1 : ℂ) * eta (act A⁻¹ τ) := by
        rw [inv_mul_cancel₀ hu0, one_mul, one_mul]
    _ = _ := by rw [h5, h4]; ring

lemma etaLaw_T : EtaLaw ModularGroup.T := by
  refine ⟨exp (2 * Real.pi * I / 24), ?_, fun τ _ => ?_⟩
  · have : 2 * (Real.pi : ℂ) * I / 24 = ((2 * Real.pi / 24 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  · have h1 : act ModularGroup.T τ = τ + 1 := by simp [act, den, ModularGroup.T]
    have h2 : den ModularGroup.T τ = 1 := by simp [den, ModularGroup.T]
    rw [h1, h2, one_cpow, mul_one, ModularForm.eta, ModularForm.eta, ← mul_assoc]
    congr 1
    · rw [Function.Periodic.qParam, Function.Periodic.qParam, ← exp_add]
      congr 1; push_cast; ring
    · refine tprod_congr fun n => ?_
      rw [eta_q_eq_pow, eta_q_eq_pow, mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]

lemma etaLaw_S : EtaLaw ModularGroup.S := by
  refine ⟨(sqrt I)⁻¹, ?_, fun τ hτ => ?_⟩
  · have h1 : ‖sqrt I ^ 2‖ = 1 := by simp [sqrt]
    rw [norm_pow] at h1
    rw [norm_inv, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1, inv_one]
  · have h1 : act ModularGroup.S τ = -1 / τ := by simp [act, den, ModularGroup.S]
    have h2 : den ModularGroup.S τ = τ := by simp [den, ModularGroup.S]
    have h3 := eta_comp_eq_csqrt_I_inv hτ
    simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h3
    rw [h1, h2, h3, mul_assoc]
    congr 2
    simp [sqrt]

/-- The transformation law of `η` holds for every matrix of `SL(2,ℤ)`. -/
theorem etaLaw (γ : SL(2, ℤ)) : EtaLaw γ := by
  have h : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact etaLaw_S
    · rw [mem_singleton_iff.1 hx]; exact etaLaw_T
  | one => exact ⟨1, norm_one, fun τ _ => by simp [act, den]⟩
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx => exact hx.inv

/-- `η` tends to zero at `i∞`. -/
lemma eta_small {ε : ℝ} (hε : 0 < ε) : ∃ Y : ℝ, 0 < Y ∧ ∀ τ : ℂ, Y ≤ τ.im → ‖eta τ‖ ≤ ε := by
  have h1 := UpperHalfPlane.isZeroAtImInfty_iff.1
    (CuspFormClass.zero_at_infty CuspForm.discriminant) (ε ^ 24) (by positivity)
  obtain ⟨Y, hY⟩ := h1
  refine ⟨max Y 1, by positivity, fun τ hτ => ?_⟩
  have hτ0 : 0 < τ.im := one_pos.trans_le ((le_max_right _ _).trans hτ)
  have h2 := hY ⟨τ, hτ0⟩ ((le_max_left _ _).trans hτ)
  have h3 : ‖eta τ‖ ^ 24 ≤ ε ^ 24 := by
    rw [← norm_pow]; exact h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num)).1 h3

/-! ### The function `η(Nτ)` -/

/-- `(N, 0; 0, 1) A = B (a, b; 0, d)` with `B ∈ SL(2,ℤ)`, `a > 0`, `d > 0` and `ad = N`. -/
lemma exists_triangular {N : ℕ} (hN : 0 < N) (A : SL(2, ℤ)) : ∃ (B : SL(2, ℤ)) (a b d : ℤ),
    0 < a ∧ 0 < d ∧ a * d = N ∧ (N : ℤ) * A 0 0 = B 0 0 * a ∧
      (N : ℤ) * A 0 1 = B 0 0 * b + B 0 1 * d ∧ A 1 0 = B 1 0 * a ∧
        A 1 1 = B 1 0 * b + B 1 1 * d := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h := A.det_coe
    rwa [Matrix.det_fin_two] at h
  set p : ℤ := N * A 0 0 with hp
  set r : ℤ := A 1 0 with hr
  have hg : 0 < Int.gcd p r := by
    refine Nat.pos_of_ne_zero fun h => ?_
    obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.1 h
    have h3 : A 0 0 = 0 := (mul_eq_zero.1 h1).resolve_left hN'.ne'
    rw [h3, h2] at hdet
    simp at hdet
  set a : ℤ := (Int.gcd p r : ℤ) with ha
  have ha0 : 0 < a := Int.natCast_pos.2 hg
  obtain ⟨p', hp'⟩ : a ∣ p := Int.gcd_dvd_left ..
  obtain ⟨r', hr'⟩ : a ∣ r := Int.gcd_dvd_right ..
  have hbez : p' * Int.gcdA p r + r' * Int.gcdB p r = 1 := by
    have h1 := Int.gcd_eq_gcd_ab p r
    rw [← ha] at h1
    have h2 : a * (p' * Int.gcdA p r + r' * Int.gcdB p r) = a * 1 := by
      rw [mul_one]
      calc _ = (a * p') * Int.gcdA p r + (a * r') * Int.gcdB p r := by ring
        _ = p * Int.gcdA p r + r * Int.gcdB p r := by rw [← hp', ← hr']
        _ = a := h1.symm
    exact mul_left_cancel₀ ha0.ne' h2
  set x := Int.gcdA p r with hx
  set y := Int.gcdB p r with hy
  -- `B = (p', -y; r', x)` and `(a, b; 0, d) = B⁻¹ (N, 0; 0, 1) A`
  refine ⟨⟨!![p', -y; r', x], by rw [Matrix.det_fin_two_of]; linarith⟩, a,
    x * (N * A 0 1) + y * A 1 1, p' * A 1 1 - r' * (N * A 0 1), ha0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · have h1 : a * (p' * A 1 1 - r' * (N * A 0 1)) = N := by
      linear_combination (-A 1 1) * hp' + N * A 0 1 * hr' + N * hdet
    exact (mul_pos_iff_of_pos_left ha0).1 (by rw [h1]; exact hN')
  · linear_combination (-A 1 1) * hp' + N * A 0 1 * hr' + N * hdet
  · linear_combination hp'
  · linear_combination (-(N : ℤ) * A 0 1) * hbez
  · linear_combination hr'
  · linear_combination (-A 1 1) * hbez

/-- The size of `η(Nτ)` at a cusp. -/
lemma atCusp_eta {N : ℕ} (hN : 0 < N) (A : SL(2, ℤ)) : ∃ a b d : ℤ, 0 < a ∧ 0 < d ∧ a * d = N ∧
    ∀ τ : ℂ, 0 < τ.im → ‖atCusp (1 / 2) (fun τ => eta (N * τ)) A τ‖ ≤ ‖eta ((a * τ + b) / d)‖ := by
  obtain ⟨B, a, b, d, ha, hd, had, h00, h01, h10, h11⟩ := exists_triangular hN A
  obtain ⟨u, hu, h1⟩ := etaLaw B
  refine ⟨a, b, d, ha, hd, had, fun τ hτ => ?_⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set z : ℂ := (a * τ + b) / d with hz
  have hzim : 0 < z.im := by
    have h2 : z.im = a * τ.im / d := by
      have : z = ((d⁻¹ : ℝ) : ℂ) * (a * τ + b) := by rw [hz]; push_cast; field_simp
      rw [this, im_ofReal_mul]; simp; ring
    rw [h2]; positivity
  have c00 : (N : ℂ) * A 0 0 = B 0 0 * a := by exact_mod_cast h00
  have c01 : (N : ℂ) * A 0 1 = B 0 0 * b + B 0 1 * d := by exact_mod_cast h01
  have c10 : (A 1 0 : ℂ) = B 1 0 * a := by exact_mod_cast h10
  have c11 : (A 1 1 : ℂ) = B 1 0 * b + B 1 1 * d := by exact_mod_cast h11
  have hden : den A τ = ((d : ℝ) : ℂ) * den B z := by
    rw [den, den, c10, c11, hz]; push_cast; field_simp; ring
  have hB := den_ne_zero B hzim.ne'
  have hact : (N : ℂ) * act A τ = act B z := by
    have h2 : act B z = ((d : ℂ) * (B 0 0 * z + B 0 1)) / (d * den B z) := by
      rw [act, mul_div_mul_left _ _ hdC]
    rw [h2, act, hden, ofReal_intCast, mul_div_assoc']
    congr 1
    rw [hz]
    field_simp
    linear_combination τ * c00 + c01
  have hcp : den A τ ^ (-((1 / 2 : ℝ) : ℂ)) * den B z ^ ((1 / 2 : ℝ) : ℂ) =
      ((d : ℝ) : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)) := by
    have h3 : (((d : ℝ) : ℂ) * den B z) ^ (-((1 / 2 : ℝ) : ℂ)) =
        ((d : ℝ) : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)) * den B z ^ (-((1 / 2 : ℝ) : ℂ)) := by
      have h4 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [cpow_def_of_ne_zero (mul_ne_zero h4 hB), cpow_def_of_ne_zero h4,
        cpow_def_of_ne_zero hB, ← exp_add, log_ofReal_mul hdR hB, ofReal_log hdR.le, add_mul]
    rw [hden, h3, mul_assoc, ← cpow_add _ _ hB]; simp
  have hnd : ‖((d : ℝ) : ℂ) ^ (-((1 / 2 : ℝ) : ℂ))‖ ≤ 1 := by
    rw [← ofReal_neg, norm_cpow_eq_rpow_re_of_pos hdR, ofReal_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num)
  rw [atCusp, hact, h1 z hzim]
  have h5 : den A τ ^ (-((1 / 2 : ℝ) : ℂ)) * (u * den B z ^ ((1 / 2 : ℝ) : ℂ) * eta z) =
      u * (((d : ℝ) : ℂ) ^ (-((1 / 2 : ℝ) : ℂ))) * eta z := by rw [← hcp]; ring
  rw [h5, norm_mul, norm_mul, hu, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hnd

/-- For `γ ∈ Γ₀(N)` the function `η(Nτ)` has the transformation law of weight `1/2`, with a factor
of modulus one. -/
lemma eta_mul_law {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (hN : 0 < N) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ τ : ℂ, 0 < τ.im →
      eta (N * act γ τ) = u * den γ τ ^ ((1 / 2 : ℝ) : ℂ) * eta (N * τ) := by
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨c, hc⟩ : (N : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  set B : SL(2, ℤ) := ⟨!![γ 0 0, N * γ 0 1; c, γ 1 1], by
    rw [Matrix.det_fin_two_of]; rw [hc] at hdet; linarith⟩ with hB
  obtain ⟨u, hu, h1⟩ := etaLaw B
  refine ⟨u, hu, fun τ hτ => ?_⟩
  have hcC : (γ 1 0 : ℂ) = N * c := by exact_mod_cast hc
  have h2 : den B (N * τ) = den γ τ := by
    rw [den, den, hcC, hB]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have h3 : act B (N * τ) = N * act γ τ := by
    rw [act, act, h2, mul_div_assoc']
    congr 1
    rw [hB]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast; ring
  have h4 : 0 < ((N : ℂ) * τ).im := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simpa using mul_pos hN' hτ
  rw [← h3, h1 _ h4, h2]

/-- **`η(Nτ)` is a cusp form of weight `1/2` for `Γ₀(N)`**, with a multiplier of modulus one. -/
theorem eta_isCuspForm {N : ℕ} (hN : 0 < N) : ∃ ν : SL(2, ℤ) → ℂ,
    IsCuspForm (1 / 2) ν (CongruenceSubgroup.Gamma0 N) (fun τ => eta (N * τ)) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hex : ∀ γ : SL(2, ℤ), ∃ u : ℂ, γ ∈ CongruenceSubgroup.Gamma0 N → ‖u‖ = 1 ∧
      ∀ τ : ℂ, 0 < τ.im →
        eta (N * act γ τ) = u * den γ τ ^ ((1 / 2 : ℝ) : ℂ) * eta (N * τ) := fun γ => by
    by_cases h : γ ∈ CongruenceSubgroup.Gamma0 N
    · obtain ⟨u, hu⟩ := eta_mul_law h hN
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ν hν using hex
  have hzero : ∀ A : SL(2, ℤ), ∀ ε > 0, ∃ Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
      ‖atCusp (1 / 2) (fun τ => eta (N * τ)) A τ‖ ≤ ε := by
    intro A ε hε
    obtain ⟨a, b, d, ha, hd, -, h1⟩ := atCusp_eta hN A
    obtain ⟨Y, hY0, hY⟩ := eta_small hε
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    refine ⟨Y * d / a, fun τ hτ => ?_⟩
    have hτ0 : 0 < τ.im := lt_of_lt_of_le (by positivity) hτ
    refine (h1 τ hτ0).trans (hY _ ?_)
    have h2 : (((a : ℂ) * τ + b) / d).im = a * τ.im / d := by
      have : ((a : ℂ) * τ + b) / d = ((d⁻¹ : ℝ) : ℂ) * (a * τ + b) := by push_cast; field_simp
      rw [this, im_ofReal_mul]; simp; ring
    rw [h2, le_div_iff₀ hdR]
    rwa [div_le_iff₀ haR, mul_comm τ.im] at hτ
  refine ⟨ν, ⟨?_, fun γ hγ => (hν γ hγ).1, fun γ hγ τ hτ => (hν γ hγ).2 τ hτ, fun A => ?_⟩, hzero⟩
  · intro τ hτ
    have hτ : 0 < τ.im := hτ
    have h4 : 0 < ((N : ℂ) * τ).im := by simpa using mul_pos hN' hτ
    exact ((differentiableAt_eta_of_mem_upperHalfPlaneSet h4).comp τ
      (by fun_prop)).differentiableWithinAt
  · obtain ⟨Y, hY⟩ := hzero A 1 one_pos
    exact ⟨1, Y, hY⟩

/-- **Proposition D.1, the cusp forms.** For `t ≥ 1` the function `η(24tτ)` is a cusp form of weight
`1/2` for `Γ₀(24t)`, with a multiplier of modulus one. -/
theorem eta_24_isCuspForm (t : ℕ+) : ∃ ν : SL(2, ℤ) → ℂ,
    IsCuspForm (1 / 2) ν (CongruenceSubgroup.Gamma0 (24 * t)) (fun τ => eta (24 * t * τ)) := by
  simpa using eta_isCuspForm (N := 24 * t) (by have := t.pos; positivity)

end ContextShadow
