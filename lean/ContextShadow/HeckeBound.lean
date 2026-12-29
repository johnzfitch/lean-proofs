/-
"Every Context Casts a Shadow", Lemma A.1 and the proof of Lemma 5.5: the coefficients of a cusp
form grow at most polynomially, and the constants `B_j` of Lemma A.1 are at most polynomial in
`1/ε`.

For a cusp form of real weight `w` on a subgroup of finite index, `|f(τ)|² (Im τ)^w` is bounded.
Parseval's identity at the height `1/n` then gives Hecke's bound `|b_n|² ≤ C n^w`. If
`|b_n| ≤ A n^m`, then `B_j = Σ_{n≥1} |b_n| (2πn)^j e^{-2π(n-1)ε}` is at most
`A (2π)^j (m+j)! (1 + 1/(2πε))^{m+j+1}`, because `n^q ≤ q! C(n+q-1, q)` and
`Σ_n C(n+q, q) x^n = (1-x)^{-q-1}`.
-/
import ContextShadow.CoefficientBounds

namespace ContextShadow

open Set Complex Filter Topology MeasureTheory
open scoped MatrixGroups Manifold Function Nat
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f : ℂ → ℂ} {b : ℕ → ℂ}

/-- For a cusp form of any real weight `w` the function `|f(τ)|² (Im τ)^w` is bounded, at all cusps
at once. -/
lemma IsCuspForm.exists_bound_real [Γ.FiniteIndex] (hf : IsCuspForm w ν Γ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SL(2, ℤ)) (z : ℂ), 0 < z.im →
      ‖atCusp w f A z‖ ^ 2 * z.im ^ w ≤ C := by
  rcases lt_or_ge 0 w with hw | hw
  · exact hf.exists_bound hw
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  choose C c hC hc hb using fun q : SL(2, ℤ) ⧸ Γ => hf.exp_decay q.out⁻¹ (y₁ := 3 / 4) (by norm_num)
  set D : SL(2, ℤ) ⧸ Γ → ℝ := fun q => C q ^ 2 * (3 / 4 : ℝ) ^ w with hD
  have hD0 : ∀ q, 0 ≤ D q := fun q => by simp only [hD]; positivity
  refine ⟨1 + ∑ q, D q, by have := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => hD0 q; linarith,
    fun A z hz => ?_⟩
  obtain ⟨B, hB⟩ := ModularGroup.exists_smul_mem_fd ⟨z, hz⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hB
  have h4 : (B • (⟨z, hz⟩ : UpperHalfPlane)).im = (act B z).im := by
    rw [← UpperHalfPlane.coe_im, ← act_coe]
  rw [h4] at h3
  have h5 := act_im_pos B hz
  have h6 : 3 / 4 ≤ (act B z).im := by nlinarith
  obtain ⟨q, γ, hγ, hq⟩ := exists_rep Γ (A * B⁻¹)
  have h7 : A = A * B⁻¹ * B := by group
  rw [← norm_sq_act A hz, h7, act_mul _ B hz, norm_sq_act _ h5, hq, hf.norm_atCusp_left hγ _ h5]
  refine le_trans ?_ ((Finset.single_le_sum (fun q _ => hD0 q) (Finset.mem_univ q)).trans
    (by linarith : ∑ q, D q ≤ 1 + ∑ q, D q))
  set x := (act B z).im
  have h8 : Real.exp (-c q * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hc q])
  have h9 : ‖atCusp w f q.out⁻¹ (act B z)‖ ≤ C q :=
    (hb q _ h6).trans (mul_le_of_le_one_right (hC q) h8)
  have h10 : x ^ w ≤ (3 / 4 : ℝ) ^ w := Real.rpow_le_rpow_of_nonpos (by norm_num) h6 hw
  calc ‖atCusp w f q.out⁻¹ (act B z)‖ ^ 2 * x ^ w ≤ C q ^ 2 * (3 / 4 : ℝ) ^ w := by gcongr
    _ = D q := rfl

/-- **Hecke's bound** for the coefficients of a cusp form of real weight `w`:
`|b_n|² ≤ C n^w`. -/
theorem IsCuspForm.coeff_sq_le [Γ.FiniteIndex] (hf : IsCuspForm w ν Γ f) (h : IsQSeries b f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖b n‖ ^ 2 ≤ C * ((n + 1 : ℕ) : ℝ) ^ w := by
  obtain ⟨C, hC, hb⟩ := hf.exists_bound_real
  refine ⟨C * Real.exp (4 * Real.pi), by positivity, fun n => ?_⟩
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  set y : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 hn
  have h1 := le_hasSum (h.parseval hy0) n fun m _ => by positivity
  have h2 : ∀ x ∈ Icc (0 : ℝ) 1, ‖f (x + y * I)‖ ^ 2 ≤ C * y ^ (-w) := fun x _ => by
    have h3 := hb 1 (x + y * I) (by simpa using hy0)
    rw [atCusp_one, show ((x : ℂ) + y * I).im = y by simp] at h3
    rw [Real.rpow_neg hy0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy0 w)]
    exact h3
  have h4 := intervalIntegral.integral_mono_on zero_le_one
    ((h.continuous_line hy0).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable (μ := volume) 0 1) h2
  have h5 : 4 * Real.pi * ((n + 1 : ℕ) : ℝ) * y = 4 * Real.pi := by
    rw [hy, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
  have h6 : y ^ (-w) = ((n + 1 : ℕ) : ℝ) ^ w := by
    rw [hy, Real.inv_rpow hn.le, Real.rpow_neg hn.le, inv_inv]
  rw [h5] at h1
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h4
  rw [h6] at h4
  have h7 := h1.trans h4
  have h8 : ‖b n‖ ^ 2 = ‖b n‖ ^ 2 * Real.exp (-(4 * Real.pi)) * Real.exp (4 * Real.pi) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [h8]
  calc _ ≤ C * ((n + 1 : ℕ) : ℝ) ^ w * Real.exp (4 * Real.pi) :=
        mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    _ = _ := by ring

/-- **The coefficients of a cusp form grow at most polynomially** (Lemma A.1): `|b_n| ≤ A n^m` for
every natural number `m ≥ w/2`. -/
theorem IsCuspForm.coeff_le [Γ.FiniteIndex] (hf : IsCuspForm w ν Γ f) (h : IsQSeries b f) {m : ℕ}
    (hm : w ≤ 2 * m) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ‖b n‖ ≤ A * ((n + 1 : ℕ) : ℝ) ^ m := by
  obtain ⟨C, hC, hb⟩ := hf.coeff_sq_le h
  refine ⟨√C, Real.sqrt_nonneg _, fun n => ?_⟩
  have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have h1 : ((n + 1 : ℕ) : ℝ) ^ w ≤ (((n + 1 : ℕ) : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt hC.le]
  exact (hb n).trans (mul_le_mul_of_nonneg_left h1 hC.le)

/-- **The constants `B_j` of Lemma A.1 are at most polynomial in `1/ε`**: if `|b_n| ≤ A n^m`, then
`B_j ≤ A (2π)^j (m+j)! (1 + 1/(2πε))^{m+j+1}`. -/
theorem qBound_le {A : ℝ} {m : ℕ} (hb : ∀ n : ℕ, ‖b n‖ ≤ A * ((n + 1 : ℕ) : ℝ) ^ m) {ε : ℝ}
    (hε : 0 < ε) (j : ℕ) : qBound b ε j ≤
      A * (2 * Real.pi) ^ j * (m + j)! * (1 + 1 / (2 * Real.pi * ε)) ^ (m + j + 1) := by
  have hp := Real.pi_pos
  have hA : 0 ≤ A := by
    have := (norm_nonneg _).trans (hb 0)
    simpa using this
  set x : ℝ := Real.exp (-(2 * Real.pi * ε)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hu : 0 < 2 * Real.pi * ε := by positivity
  have hx1 : x < 1 := by rw [hx, Real.exp_lt_one_iff]; linarith
  have hxn : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0.le]
  have hG := ((hasSum_choose_mul_geometric_of_norm_lt_one (m + j) hxn).mul_left
    (A * (2 * Real.pi) ^ j * (m + j)!))
  have hle : ∀ n : ℕ, ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j * Real.exp (-(2 * Real.pi * n * ε)) ≤
      A * (2 * Real.pi) ^ j * (m + j)! * (((n + (m + j)).choose (m + j) : ℝ) * x ^ n) := by
    intro n
    have e1 : Real.exp (-(2 * Real.pi * n * ε)) = x ^ n := by
      rw [hx, ← Real.exp_nat_mul]; congr 1; ring
    have e2 : (((n + 1 : ℕ) : ℝ)) ^ (m + j) ≤
        ((m + j)! : ℝ) * ((n + (m + j)).choose (m + j) : ℝ) := by
      have := (Nat.pow_succ_le_ascFactorial (n + 1) (m + j)).trans_eq
        (Nat.ascFactorial_eq_factorial_mul_choose n (m + j))
      exact_mod_cast this
    rw [e1, mul_pow]
    calc ‖b n‖ * ((2 * Real.pi) ^ j * ((n + 1 : ℕ) : ℝ) ^ j) * x ^ n
        ≤ A * ((n + 1 : ℕ) : ℝ) ^ m * ((2 * Real.pi) ^ j * ((n + 1 : ℕ) : ℝ) ^ j) * x ^ n := by
          gcongr; exact hb n
      _ = A * (2 * Real.pi) ^ j * (((n + 1 : ℕ) : ℝ) ^ (m + j) * x ^ n) := by rw [pow_add]; ring
      _ ≤ A * (2 * Real.pi) ^ j * (((m + j)! : ℝ) * ((n + (m + j)).choose (m + j) : ℝ) * x ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 (by positivity)) (by positivity)
      _ = _ := by ring
  have h0 : ∀ n : ℕ, 0 ≤ ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j *
      Real.exp (-(2 * Real.pi * n * ε)) := fun n => by positivity
  have hs := (Summable.of_nonneg_of_le h0 hle hG.summable).hasSum
  have h1 := hasSum_le hle hs hG
  rw [qBound]
  refine h1.trans ?_
  have h2 : 1 / (1 - x) ≤ 1 + 1 / (2 * Real.pi * ε) := by
    have h3 : x ≤ 1 / (1 + 2 * Real.pi * ε) := by
      rw [hx, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * Real.pi * ε)])
    have h4 : 2 * Real.pi * ε / (1 + 2 * Real.pi * ε) ≤ 1 - x := by
      have : 1 - 1 / (1 + 2 * Real.pi * ε) = 2 * Real.pi * ε / (1 + 2 * Real.pi * ε) := by
        field_simp; ring
      linarith
    calc 1 / (1 - x) ≤ 1 / (2 * Real.pi * ε / (1 + 2 * Real.pi * ε)) :=
          one_div_le_one_div_of_le (by positivity) h4
      _ = _ := by field_simp; ring
  have h5 : 1 / (1 - x) ^ (m + j + 1) = (1 / (1 - x)) ^ (m + j + 1) := by rw [one_div_pow]
  rw [h5]
  have h6 : 0 ≤ 1 / (1 - x) := by
    have : 0 < 1 - x := by linarith
    positivity
  gcongr

end ContextShadow
