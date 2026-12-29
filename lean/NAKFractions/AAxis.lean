/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Section 2: the Meixner–Pollaczek
recurrence (Definition 2.1, Lemma 2.2) and the Jacobi fraction on the A-axis (Theorem 2.3).

The paper takes the convergence from the determinacy of the moment problem (Carleman's criterion).
Here the Stieltjes transform is written as `S(z) = -2i h₀ ∫₀^∞ e^{2izφ} (sech φ)^{2λ} dφ` for
`Im z > 0` (`stieltjes_eq_hypI`), and the integrals `∫₀^∞ e^{2izφ} (tanh φ)ⁿ (sech φ)^{2λ} dφ` are a
square-summable solution of the recurrence, so `tendsto_approx_of_rec` gives the value. Moments are
not used. The proof is the same for every `λ > 0`, and Theorem 2.3 is the case `λ = 3/4`.
-/
import NAKFractions.Binomial
import NAKFractions.Symbols
import Mathlib.Algebra.Polynomial.Monic

namespace NAKFractions

open Filter Topology MeasureTheory Set Complex
open scoped Real

/-! ### Definition 2.1 and Lemma 2.2 -/

section Polynomials

open Polynomial

/-- **Definition 2.1**: the Meixner–Pollaczek polynomials `P_n^{(λ)}(ξ; φ)`, defined by the
recurrence `(n+1) P_{n+1} = 2(ξ sin φ + (n+λ) cos φ) P_n - (n+2λ-1) P_{n-1}` with `P_{-1} = 0`,
`P₀ = 1`. -/
noncomputable def MP (lam φ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2 * (X * C (Real.sin φ) + C (lam * Real.cos φ))
  | n + 2 => C ((n + 2 : ℝ)⁻¹) *
      (2 * (X * C (Real.sin φ) + C ((n + 1 + lam) * Real.cos φ)) * MP lam φ (n + 1) -
        C (n + 1 + 2 * lam - 1) * MP lam φ n)

/-- The recurrence of Definition 2.1 as printed, for `n ≥ 1`; `MP lam φ 0 = 1`, and the case `n = 0`
is `MP_one`. -/
theorem MP_rec (lam φ : ℝ) (n : ℕ) :
    C ((n : ℝ) + 2) * MP lam φ (n + 2) =
      2 * (X * C (Real.sin φ) + C ((n + 1 + lam) * Real.cos φ)) * MP lam φ (n + 1) -
        C (n + 1 + 2 * lam - 1) * MP lam φ n := by
  have h : ((n : ℝ) + 2) * ((n : ℝ) + 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [MP, ← mul_assoc, ← C_mul, h, C_1, one_mul]

theorem MP_one (lam φ : ℝ) :
    MP lam φ 1 = 2 * (X * C (Real.sin φ) + C ((0 + lam) * Real.cos φ)) * MP lam φ 0 := by
  rw [MP, MP, mul_one, zero_add]

/-- `P̂_n^{(λ)}(ξ) = (n!/2ⁿ) P_n^{(λ)}(ξ; π/2)`. -/
noncomputable def monicMP (lam : ℝ) (n : ℕ) : ℝ[X] :=
  C ((n.factorial : ℝ) / 2 ^ n) * MP lam (π / 2) n

@[simp] lemma monicMP_zero (lam : ℝ) : monicMP lam 0 = 1 := by simp [monicMP, MP]

@[simp] lemma monicMP_one (lam : ℝ) : monicMP lam 1 = X := by
  have h : (C (2⁻¹ : ℝ) * 2 : ℝ[X]) = 1 := by
    rw [← C_ofNat, ← C_mul]; norm_num
  simp [monicMP, MP, ← mul_assoc, h]

/-- **Lemma 2.2**, the recurrence
`P̂_{n+1} = ξ P̂_n - (n(n+2λ-1)/4) P̂_{n-1}`, with the index `n + 1` for the paper's `n`. -/
theorem monicMP_rec (lam : ℝ) (n : ℕ) :
    monicMP lam (n + 2) =
      X * monicMP lam (n + 1) - C ((n + 1) * (n + 1 + 2 * lam - 1) / 4) * monicMP lam n := by
  have h1 : (((n + 2).factorial : ℝ) / 2 ^ (n + 2)) =
      (n.factorial : ℝ) / 2 ^ n * ((n + 1) / 4) * (n + 2) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have h2 : ((n + 1).factorial : ℝ) / 2 ^ (n + 1) = n.factorial / 2 ^ n * ((n + 1) / 2) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h3 : (C (((n : ℝ) + 1) / 4) * 2 : ℝ[X]) = C (((n : ℝ) + 1) / 2) := by
    rw [← C_ofNat, ← C_mul]; congr 1; ring
  have h4 : C ((n + 1) * (n + 1 + 2 * lam - 1) / 4 : ℝ) =
      C (((n : ℝ) + 1) / 4) * C ((n + 1 : ℝ) + 2 * lam - 1) := by rw [← C_mul]; congr 1; ring
  have h5 := MP_rec lam (π / 2) n
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, C_0, add_zero, C_1, mul_one] at h5
  rw [monicMP, monicMP, monicMP, h1, h2, h4]
  rw [C_mul (a := (n.factorial : ℝ) / 2 ^ n * ((n + 1) / 4)), mul_assoc, h5, C_mul, C_mul, ← h3]
  ring

lemma monicMP_aux (lam : ℝ) (n : ℕ) : (monicMP lam n).Monic ∧ (monicMP lam n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [monic_X]
  | more n h1 h2 =>
    have h3 : (X * monicMP lam (n + 1)).Monic := monic_X.mul h2.1
    have h4 : (X * monicMP lam (n + 1)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul h2.1, natDegree_X, h2.2]; ring
    have h5 : (C ((n + 1) * (n + 1 + 2 * lam - 1) / 4 : ℝ) * monicMP lam n).natDegree <
        (X * monicMP lam (n + 1)).natDegree := by
      rw [h4]
      refine (natDegree_C_mul_le _ _).trans_lt ?_
      rw [h1.2]; omega
    rw [monicMP_rec]
    exact ⟨h3.sub_of_left (degree_lt_degree h5),
      by rw [natDegree_sub_eq_left_of_natDegree_lt h5, h4]⟩

/-- **Lemma 2.2**, the polynomials `P̂_n` are monic. -/
theorem monicMP_monic (lam : ℝ) (n : ℕ) : (monicMP lam n).Monic := (monicMP_aux lam n).1

theorem monicMP_natDegree (lam : ℝ) (n : ℕ) : (monicMP lam n).natDegree = n :=
  (monicMP_aux lam n).2

/-- The denominators of the convergents of the Jacobi fraction with `β_n = n(n+2λ-1)/4` are the
polynomials `P̂_n` (Step 3 of the proof of Theorem 2.3). -/
theorem den_eq_monicMP (lam : ℝ) (z : ℂ) (n : ℕ) :
    den (fun _ => z) (fun n => -(((n + 1 : ℕ) * ((n + 1 : ℕ) + 2 * lam - 1) / 4 : ℝ) : ℂ)) n =
      (monicMP lam n).aeval z := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h1 h2 =>
    rw [den_add_two, h1, h2, monicMP_rec]
    simp
    ring

end Polynomials

/-! ### The Stieltjes transform -/

/-- The Stieltjes transform `S(z) = ∫_ℝ |Γ(λ+iξ)|²/(2π Γ(2λ)) · 1/(z - ξ) dξ`. -/
noncomputable def stieltjes (lam : ℝ) (z : ℂ) : ℂ :=
  ∫ ξ : ℝ, ((symb lam ξ / (2 * π) : ℝ) : ℂ) / (z - ξ)

/-- The Stieltjes transform `S_A(z) = 1/(2π Γ(3/2)) ∫_ℝ |Γ(3/4+iξ)|²/(z - ξ) dξ` of Theorem 2.3. -/
noncomputable def stieltjesA (z : ℂ) : ℂ :=
  1 / (2 * π * Real.Gamma (3 / 2)) * ∫ ξ : ℝ, ((‖Gamma (3 / 4 + I * ξ)‖ ^ 2 : ℝ) : ℂ) / (z - ξ)

/-- The dilation spectral measure `dν_{3/2}(ξ) = T̃_{3/2}(ξ) dξ/(2π)` of Section 2. -/
noncomputable def nuA : Measure ℝ :=
  volume.withDensity fun ξ => ENNReal.ofReal (symbolT ξ / (2 * π))

lemma stieltjesA_eq (z : ℂ) : stieltjesA z = stieltjes (3 / 4) z := by
  rw [stieltjesA, stieltjes, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [← symbolT_eq, symbolT]
  push_cast
  ring

/-- The integral that defines `S(z)` converges absolutely for `z` off the real axis. -/
theorem integrable_stieltjes {lam : ℝ} (h : 0 < lam) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable fun ξ : ℝ => ((symb lam ξ / (2 * π) : ℝ) : ℂ) / (z - ξ) := by
  have hne : ∀ ξ : ℝ, z - ξ ≠ 0 := fun ξ h0 => hz (by simpa using congr_arg im h0)
  have hc : Continuous fun ξ : ℝ => (z - ξ)⁻¹ :=
    (continuous_const.sub continuous_ofReal).inv₀ hne
  refine (((integrable_symb h).div_const (2 * π)).ofReal (𝕜 := ℂ)).mul_bdd (c := |z.im|⁻¹)
    hc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.2 hz) ?_
  simpa using abs_im_le_norm (z - ξ)

/-- The integral that defines `S_A(z)` converges absolutely for `z` off the real axis. -/
theorem integrable_stieltjesA {z : ℂ} (hz : z.im ≠ 0) :
    Integrable fun ξ : ℝ => ((‖Gamma (3 / 4 + I * ξ)‖ ^ 2 : ℝ) : ℂ) / (z - ξ) := by
  have h1 := (integrable_stieltjes (lam := 3 / 4) (by norm_num) hz).const_mul
    (2 * π * Real.Gamma (3 / 2) : ℂ)
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hG : (Real.Gamma (3 / 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (by norm_num)).ne'
  refine h1.congr (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [← symbolT_eq, symbolT]
  push_cast
  field_simp

/-- `S_A(z) = ∫ dν_{3/2}(ξ)/(z - ξ)`, the first form of the definition in Theorem 2.3. -/
theorem stieltjesA_eq_measure (z : ℂ) : stieltjesA z = ∫ ξ, 1 / (z - ξ) ∂nuA := by
  have hm : Measurable fun ξ : ℝ => ENNReal.ofReal (symbolT ξ / (2 * π)) := by
    have h1 : symbolT = symb (3 / 4) := funext symbolT_eq
    rw [h1]
    exact ((continuous_symb (by norm_num)).measurable.div_const _).ennreal_ofReal
  rw [stieltjesA_eq, nuA, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), stieltjes]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have h2 : 0 ≤ symbolT ξ / (2 * π) := by
    rw [symbolT_eq]
    exact div_nonneg (symb_nonneg (by norm_num) ξ) (by positivity)
  simp only
  rw [ENNReal.toReal_ofReal h2, symbolT_eq, real_smul, mul_one_div]

/-- `S(z) = -2i · 2^{-2λ} ∫₀^∞ e^{2izφ} (sech φ)^{2λ} dφ` for `Im z > 0`. -/
theorem stieltjes_eq_hypI {lam : ℝ} (h : 0 < lam) {z : ℂ} (hz : 0 < z.im) :
    stieltjes lam z = -2 * I * 2 ^ (-(2 * lam) : ℂ) * hypI 0 (2 * lam) (-2 * I * z) := by
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  -- `1/(z - ξ)` as an integral
  have h1 : ∀ ξ : ℝ, ((symb lam ξ / (2 * π) : ℝ) : ℂ) / (z - ξ) =
      ∫ φ in Ioi (0 : ℝ), (symb lam ξ : ℂ) * cexp (-2 * I * ξ * φ) *
        (-I / π * cexp (2 * I * z * φ)) := by
    intro ξ
    have hre : (2 * I * (z - ξ)).re < 0 := by simp; linarith
    have hne : z - ξ ≠ 0 := fun h0 => by
      have := congr_arg im h0
      simp at this; linarith
    have h2 : ∀ φ : ℝ, (symb lam ξ : ℂ) * cexp (-2 * I * ξ * φ) *
        (-I / π * cexp (2 * I * z * φ)) =
        (symb lam ξ : ℂ) * (-I / π) * cexp (2 * I * (z - ξ) * φ) := by
      intro φ
      rw [show 2 * I * (z - ξ) * φ = -2 * I * ξ * φ + 2 * I * z * φ by ring, Complex.exp_add]
      ring
    simp_rw [h2]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hre]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast
    field_simp
  have h2 : Integrable (Function.uncurry fun (ξ φ : ℝ) => (symb lam ξ : ℂ) *
      cexp (-2 * I * ξ * φ) * (-I / π * cexp (2 * I * z * φ)))
      (volume.prod (volume.restrict (Ioi 0))) := by
    have hre : (2 * I * z).re < 0 := by simp; linarith
    have h3 := (integrable_symb h).ofReal (𝕜 := ℂ).mul_prod
      ((integrableOn_exp_mul_complex_Ioi hre 0).const_mul (-I / π))
    refine h3.mono ?_ (Eventually.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have := continuous_symb h
      simp only [Function.uncurry_def]
      fun_prop
    · simp only [Function.uncurry_def]
      rw [norm_mul, norm_mul]
      have : ‖cexp (-2 * I * p.1 * p.2)‖ = 1 := by
        rw [show (-2 * I * p.1 * p.2 : ℂ) = ((-2 * p.1 * p.2 : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I]
      rw [this, mul_one, ← norm_mul]
      exact le_rfl
  rw [stieltjes]
  simp_rw [h1]
  rw [integral_integral_swap h2, hypI, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun φ hφ => ?_
  rw [integral_mul_const]
  have h3 := integral_symb_mul_exp h (-φ)
  have h4 : ∀ ξ : ℝ, (symb lam ξ : ℂ) * cexp (-2 * I * ξ * φ) =
      (symb lam ξ : ℂ) * cexp (2 * I * ξ * ((-φ : ℝ) : ℂ)) := fun ξ => by
    congr 2; push_cast; ring
  simp_rw [h4]
  rw [h3, Real.cosh_neg, hyp, cpow_zero, cpow_sub _ _ two_ne_zero, cpow_one, cpow_neg]
  rw [show -(-2 * I * z) * φ = 2 * I * z * φ by ring, cpow_neg]
  field_simp

lemma stieltjes_conj (lam : ℝ) (z : ℂ) :
    stieltjes lam ((starRingEnd ℂ) z) = (starRingEnd ℂ) (stieltjes lam z) := by
  rw [stieltjes, stieltjes, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [map_div₀, map_sub, conj_ofReal, conj_ofReal]

/-! ### The fraction -/

lemma not_summable_inv_sqrt {l : ℝ} (hl : 0 < l) :
    ¬ Summable fun n : ℕ => 1 / √(((n : ℝ) + 1) * (n + l)) := by
  intro hs
  have h1 : Summable fun n : ℕ => 1 / ((n : ℝ) + (1 + l)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    refine one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_pos (by linarith : (0 : ℝ) < n + 1) hl]
  have h2 := (Real.summable_one_div_nat_add_rpow (1 + l) 1).1 (h1.congr fun n => by
    rw [Real.rpow_one, abs_of_pos (by positivity)])
  exact lt_irrefl _ h2

/-- The fraction `1/(x + l/(x + 2(l+1)/(x + 3(l+2)/(…))))` is `∫₀^∞ e^{-xφ} (sech φ)^l dφ`, for
`Re x > 0` and `l > 0`. -/
theorem tendsto_approx_hypI {l : ℝ} (hl : 0 < l) {x : ℂ} (hx : 0 < x.re) :
    Tendsto (approx (fun _ => x) fun n => (((n + 1) * (n + l) : ℝ) : ℂ)) atTop
      (𝓝 (hypI 0 l x)) := by
  have hcos : ∀ φ : ℝ, 0 < Real.cosh φ := Real.cosh_pos
  have hre : ∀ k : ℕ, ((k : ℂ)).re = k := fun k => natCast_re k
  have key := tendsto_approx_of_rec (β := fun n => ((n : ℝ) + 1) * (n + l)) (x := fun _ => x)
    (P := fun n => (n + 1 : ℂ)) (Q := fun n => (n + l : ℂ)) (J := fun n => hypI n l x)
    (fun n => by have := hl; positivity) (not_summable_inv_sqrt hl) hx (fun _ => le_rfl)
    (fun n => by push_cast; ring) (fun n => ?_) ?_ ?_
  · have h0 : x * hypI 0 l x + l * hypI 1 l x = 1 := hypI_zero hx (by simpa using hl)
    simpa [h0] using key
  · have := hypI_rec (s := n + 1) (l := l) hx (by rw [add_re, natCast_re, one_re]; positivity)
      (by simpa using hl)
      (by simp; linarith [n.cast_nonneg (α := ℝ)])
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [add_sub_cancel_right] at this
    rw [this]
    ring_nf
  · -- square summability
    refine summable_sq (C := 1) hx (h := fun k φ => Real.tanh φ ^ (k : ℝ) * Real.cosh φ ^ (-l))
      (fun k => Finset.prod_nonneg fun i _ => by positivity) (fun k => ?_) (fun k => ?_) ?_
      (fun k => ?_)
    · exact integrableOn_exp_tanh_cosh hx (by linarith [k.cast_nonneg (α := ℝ)]) hl.le
        (by positivity)
    · refine (integrableOn_exp_tanh_cosh (σ := 2 * k) (m := 2 * l) hx
        (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity) (by positivity)).congr_fun
        (fun φ hφ => ?_) measurableSet_Ioi
      simp only
      rw [mul_pow, ← Real.rpow_mul_natCast (tanh_pos hφ).le, ← Real.rpow_mul_natCast (hcos φ).le]
      push_cast
      ring_nf
    · intro N φ hφ
      have ht := tanh_pos hφ
      have ht2 : |Real.tanh φ ^ 2| < 1 := by
        rw [abs_of_pos (by positivity)]; exact Real.tanh_sq_lt_one φ
      have h1 := hasSum_binomial_real l ht2
      have h2 := sum_le_hasSum (Finset.range N) (fun k _ => mul_nonneg
        (Finset.prod_nonneg fun i _ => by positivity) (by positivity)) h1
      have h3 : 0 < (1 - Real.tanh φ ^ 2) ^ l :=
        Real.rpow_pos_of_pos (by linarith [Real.tanh_sq_lt_one φ]) _
      rw [le_div_iff₀ h3, Finset.sum_mul] at h2
      refine (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)).trans h2
      have h4 : ∏ i ∈ Finset.range k, ‖(i + l : ℂ)‖ / ‖(i + 1 : ℂ)‖ =
          ∏ i ∈ Finset.range k, (l + i) / (i + 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have e1 : (i + l : ℂ) = ((l + i : ℝ) : ℂ) := by push_cast; ring
        have e2 : (i + 1 : ℂ) = ((i + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [e1, e2, norm_real, norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
      have h5 : (Real.cosh φ ^ (-l)) ^ 2 = (1 - Real.tanh φ ^ 2) ^ l := by
        rw [one_sub_tanh_sq, Real.inv_rpow (by positivity), Real.rpow_neg (hcos φ).le, inv_pow,
          ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hcos φ).le,
          ← Real.rpow_mul (hcos φ).le, mul_comm]
      rw [h4, mul_pow, h5, Real.rpow_natCast]
      ring
    · simpa using norm_hypI_le (s := k) (l := l) (x := x)
  · have h0 : x * hypI 0 l x + l * hypI 1 l x = 1 := hypI_zero hx (by simpa using hl)
    simp [h0]

lemma approx_conj (x β : ℕ → ℂ) (N : ℕ) :
    approx (fun n => (starRingEnd ℂ) (x n)) (fun n => (starRingEnd ℂ) (β n)) N =
      (starRingEnd ℂ) (approx x β N) := by
  rw [approx, approx, tail_conj, map_div₀, map_one]

/-- **Theorem 2.3 for every `λ > 0`.** The Stieltjes transform of `|Γ(λ+iξ)|² dξ/(2π Γ(2λ))` is
the convergent fraction `h₀/(z - β₁/(z - β₂/(…)))` with `β_n = n(n+2λ-1)/4` and `h₀ = 2^{-2λ}`, for
every `z` off the real axis. `β_0` does not occur in the fraction. -/
theorem stieltjes_jfraction {lam : ℝ} (h : 0 < lam) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (jfrac (2 ^ (-(2 * lam) : ℂ)) (fun _ => z)
      fun n => ((n * (n + 2 * lam - 1) / 4 : ℝ) : ℂ)) atTop (𝓝 (stieltjes lam z)) := by
  -- the upper half-plane
  have upper : ∀ w : ℂ, 0 < w.im → Tendsto (jfrac (2 ^ (-(2 * lam) : ℂ)) (fun _ => w)
      fun n => ((n * (n + 2 * lam - 1) / 4 : ℝ) : ℂ)) atTop (𝓝 (stieltjes lam w)) := by
    intro w hw
    have hl : (0 : ℝ) < 2 * lam := by linarith
    have key := tendsto_approx_hypI hl (x := -2 * I * w) (by simp; linarith)
    rw [stieltjes_eq_hypI h hw]
    have h2 : (-2 * I : ℂ) ≠ 0 := by simp
    have h3 : ∀ N, jfrac (2 ^ (-(2 * lam) : ℂ)) (fun _ => w)
        (fun n => ((n * (n + 2 * lam - 1) / 4 : ℝ) : ℂ)) N =
        -2 * I * 2 ^ (-(2 * lam) : ℂ) * approx (fun _ => -2 * I * w)
          (fun n => (((n + 1) * (n + 2 * lam) : ℝ) : ℂ)) N := by
      intro N
      rw [jfrac_eq, approx_scale h2]
      have e : (fun n : ℕ => (-2 * I) ^ 2 *
          -((((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 2 * lam - 1) / 4 : ℝ) : ℂ)) =
          fun n : ℕ => (((n + 1) * (n + 2 * lam) : ℝ) : ℂ) := by
        ext n
        rw [mul_pow, I_sq]; push_cast; ring
      rw [e]; ring
    rw [show ((2 : ℂ) * lam) = ((2 * lam : ℝ) : ℂ) by push_cast; ring] at h3 ⊢
    exact (key.const_mul _).congr fun N => (h3 N).symm
  rcases lt_or_gt_of_ne hz with hz' | hz'
  · have h1 := upper ((starRingEnd ℂ) z) (by simpa using hz')
    rw [stieltjes_conj] at h1
    have h2 := (Complex.continuous_conj.tendsto _).comp h1
    rw [conj_conj] at h2
    refine h2.congr fun N => ?_
    have h4 : (starRingEnd ℂ) (2 ^ (-(2 * lam) : ℂ)) = 2 ^ (-(2 * lam) : ℂ) := by
      rw [show (2 : ℂ) ^ (-(2 * lam) : ℂ) = ((2 ^ (-(2 * lam)) : ℝ) : ℂ) by
        rw [ofReal_cpow two_pos.le]; push_cast; rfl, conj_ofReal]
    simp only [Function.comp]
    rw [jfrac_eq, jfrac_eq, map_mul, h4, ← approx_conj]
    simp only [conj_conj, map_neg, conj_ofReal]
  · exact upper z hz'

lemma two_cpow_neg : (2 : ℂ) ^ (-(2 * ((3 / 4 : ℝ) : ℂ))) = 1 / (2 * √2) := by
  have h1 : (2 : ℝ) ^ (-(3 / 2) : ℝ) = 1 / (2 * √2) := by
    rw [Real.rpow_neg two_pos.le, one_div]
    congr 1
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos,
      Real.rpow_one]
  have h2 := congr_arg ((↑) : ℝ → ℂ) h1
  rw [ofReal_cpow two_pos.le] at h2
  push_cast at h2 ⊢
  rw [← h2]
  norm_num

/-- **Theorem 2.3 (A-axis Jacobi continued fraction).** For `z ∈ ℂ ∖ ℝ` the fraction
`h₀/(z - β₁/(z - β₂/(z - ⋯)))` with `β_n = n(2n+1)/8` and `h₀ = 1/(2√2)` converges to `S_A(z)`. -/
theorem A_jfraction {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (jfrac (1 / (2 * √2)) (fun _ => z) fun n => ((n * (2 * n + 1) / 8 : ℝ) : ℂ)) atTop
      (𝓝 (stieltjesA z)) := by
  have h := stieltjes_jfraction (lam := 3 / 4) (by norm_num) hz
  rw [two_cpow_neg] at h
  rw [stieltjesA_eq]
  have e : (fun n : ℕ => ((n * (2 * n + 1) / 8 : ℝ) : ℂ)) =
      fun n : ℕ => ((n * (n + 2 * (3 / 4) - 1) / 4 : ℝ) : ℂ) := by
    ext n; push_cast; ring
  rw [e]
  exact h

/-- The zeroth moment of Theorem 2.3: `ν_{3/2}(ℝ) = h₀ = 1/(2√2)`. -/
theorem nuA_univ : nuA univ = ENNReal.ofReal (1 / (2 * √2)) := by
  have h0 := integral_symb_mul_exp (lam := 3 / 4) (by norm_num) 0
  have h1 : ∫ ξ : ℝ, symb (3 / 4) ξ = 2 * π * (1 / (2 * √2)) := by
    have h2 : ((∫ ξ : ℝ, symb (3 / 4) ξ : ℝ) : ℂ) = ((2 * π * (1 / (2 * √2)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Real.cosh_zero, ofReal_one,
        one_cpow] at h0
      rw [h0]
      have h3 := two_cpow_neg
      rw [cpow_sub _ _ two_ne_zero, cpow_one, div_eq_mul_inv, ← cpow_neg, h3]
      push_cast; ring
    exact_mod_cast h2
  have hi := (integrable_symb (lam := 3 / 4) (by norm_num)).div_const (2 * π)
  have h2 : (fun ξ => symbolT ξ / (2 * π)) = fun ξ => symb (3 / 4) ξ / (2 * π) := by
    ext ξ; rw [symbolT_eq]
  rw [nuA, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h2 ▸ hi) (Eventually.of_forall fun ξ => ?_)]
  · rw [h2, integral_div, h1]
    congr 1
    have := Real.pi_pos
    field_simp
  · rw [symbolT_eq]
    exact div_nonneg (symb_nonneg (by norm_num) ξ) (by positivity)

/-- The denominator of the `n`-th convergent in Theorem 2.3 is `P̂_n^{(3/4)}(z)`. -/
theorem den_eq_monicMP_A (z : ℂ) (n : ℕ) :
    den (fun _ => z) (fun n => -(((n + 1 : ℕ) * (2 * (n + 1 : ℕ) + 1) / 8 : ℝ) : ℂ)) n =
      (monicMP (3 / 4) n).aeval z := by
  rw [← den_eq_monicMP]
  congr 1
  ext n; push_cast; ring

/-! ### Remark 2.2 -/

/-- **Remark 2.2**: `n(2n+1)/8 = n(n+2λ-1)/4` at `λ = 3/4`. At `λ = 1` the coefficient is
`n(n+1)/4`, and at `λ = 1/4` it is `n(2n-1)/8`. `stieltjes_jfraction` covers these cases too. -/
theorem beta_pattern (n : ℝ) :
    n * (2 * n + 1) / 8 = n * (n + 2 * (3 / 4) - 1) / 4 ∧
      n * (n + 2 * 1 - 1) / 4 = n * (n + 1) / 4 ∧
        n * (n + 2 * (1 / 4) - 1) / 4 = n * (2 * n - 1) / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

end NAKFractions
